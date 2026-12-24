import MoulinMajority.Sessions.Proof.Base
import MoulinMajority.Sessions.Proof.Eval
open Common.Threshold
noncomputable section
namespace MoulinMajority.Sessions
open Classical Finset Function Moulin.Proof
open Shared.Games
variable {G : Setup} {V : Type} {Y : Type} {D : Form G V Y}

abbrev Root (G : Setup) := MoulinMajority.Party G → ℕ ⊕ ℕ
def up (root : Root G) (d : Transcript G) : Transcript G := ⟨d.task, d.past.dropLast ++ [{ nonces := root }]⟩
def Rooted (l : List (Broadcast G)) : Prop := ∃ p, l = p ++ [({} : Broadcast G)]
def ridOf (t : Task G) (root : Root G) : SessionId G := (t, fun j => if j ∈ t.parties ∪ t.receivers then some (root j) else none, 0)
variable {root : Root G} {d : Transcript G} {r : Broadcast G}
theorem up_rid : (up root d).sid = some (ridOf d.task root) := by simp [up, Transcript.sid, ridOf]
theorem Rooted.cons {l : List (Broadcast G)} (h : Rooted l) : Rooted (r :: l) := let ⟨p, e⟩ := h; ⟨r :: p, by rw [e]; rfl⟩
theorem up_cons (h : Rooted d.past) : up root ⟨d.task, r :: d.past⟩ = ⟨(up root d).task, r :: (up root d).past⟩ := by
  obtain ⟨p, e⟩ := h; simp [up, e, List.dropLast_cons_of_ne_nil]
theorem up_length (h : Rooted d.past) : (up root d).past.length = d.past.length := by obtain ⟨p, e⟩ := h; simp [up, e]
theorem up_after (h : Rooted d.past) : up root d.afterCommit = (up root d).afterCommit ∧ Rooted d.afterCommit.past ∧
    (up root d.afterCommit).reply 4 = d.afterCommit.reply 4 := by
  obtain ⟨t, past⟩ := d
  obtain ⟨p, rfl⟩ : ∃ p, past = p ++ [({} : Broadcast G)] := h
  have (t : Task G) (q : List (Broadcast G)) : (up root ⟨t, q ++ [({} : Broadcast G)]⟩).reply 4 = (⟨t, q ++ [({} : Broadcast G)]⟩ : Transcript G).reply 4 := by
    simp [up, Transcript.reply]
  by_cases k : t.slots = 0
  · simp only [Transcript.afterCommit, up, if_pos k]; exact ⟨(if_pos k).symm, ⟨p, rfl⟩, this t p⟩
  have e (x : Broadcast G) : (⟨t, p ++ [x]⟩ : Transcript G).afterCommit =
      ⟨t.afterCommit, (p.reverse.take 2 ++ p.reverse.getD 5 {} :: p.reverse.drop 4).reverse ++ [x]⟩ := by
    simp [Transcript.afterCommit, k, Transcript.reply]
  rw [e]
  exact ⟨by simp only [up, List.dropLast_concat, e], ⟨_, rfl⟩, this ..⟩
def ownWith (T : Table G) (a : PrepRun G) : PartyState G :=
  ⟨fun j => (a.own.1.named j).getD (if j ∈ G.corrupt then 0 else (T a.party j, T j a.party)), a.own.1.received, a.own.2⟩
theorem own_eq {w : World G} {a : PrepRun G} {I T} (e : a.transcript.sid = some I) (h : w.tables.lookup I = some T) :
    w.own a = ownWith T a := by simp only [World.own, e, Option.bind_some, h, Option.getD_some]; rfl

structure Live (root : Root G) (T : Table G) (p : Place G) (a : Batch G) (a' : PrepRun G) : Prop where
  (past : p.past = a.transcript.past) (rooted : Rooted a.transcript.past) (seat : a'.party = a.party) (dg : a'.transcript = up root a.transcript)
  (head : a'.log.head? = a.log.head?) (own : a.own = ownWith T a')
  flow : ∀ k ∈ a.wait, ∃ m b, a.log.head? = some (m, b) ∧ (PartySteps.send m k).Locks
structure Phased (root : Root G) (i : MoulinMajority.Party G) (t : Task G) (k : ℕ) (p : Place G) (a : Phase G) (a' : OnlineRun G) : Prop where
  (seat : a.party = i) (seat' : a'.party = i) (task : a.transcript.task = t.afterCommit) (past : p.past = a.transcript.past) (rooted : Rooted a.transcript.past)
  (dg : a'.transcript = up root a.transcript) (own : a'.own.2 = a.own) (head : a'.log.head? = a.log.head?) (wait : a'.wait = a.wait)
  (kept : a'.result.join = a.result.join) (waits : p.waits = a.wait.isSome)
  flow : ∀ κ ∈ a.wait, ∃ m b, a.log.head? = some (m, b) ∧ Calm (if k = 0 then 0 else 1) p.took (.send m κ)
def Phases (u : State G) (root : Root G) (i : MoulinMajority.Party G) (t : Task G) (ms : ℕ → Option (Phase G)) (ps : ℕ → Option (Place G)) : Prop :=
  ∀ k, ms k = none ∧ ps k = none ∨ ∃ a p a', ms k = some a ∧ ps k = some p ∧ u.runs[p.no]? = some a' ∧ Phased root i t k p a a'
def Party (I : Ideal G) (B : Books D) (z : GameState G) (i : MoulinMajority.Party G) (n : ℕ) (m : Memory G) (b : Book G) : Prop :=
  i ∉ G.corrupt ∧ b.t.Ok ∧ (∃ S key K, b.t = .batch S key K ∧ (i, key) ∈ B.kept) ∧ ∃ a a' root T, m.batch = some a ∧
    B.nonces.lookup (n, b.t) = some root ∧ I.tabs.lookup (n, b.t) = some T ∧ root i = .inl b.batch.no ∧ z.1.runs[b.batch.no]? = some a' ∧
    a.party = i ∧ a.transcript.task = b.t ∧ a'.wait = a.wait ∧ b.batch.waits = a.wait.isSome ∧ (a.wait.isSome → Live root T b.batch a a') ∧
    Phases z.2 root i b.t m.phases b.phases
def freshRun (j : MoulinMajority.Party G) (t : Task G) : PrepRun G := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], (t.plan.party t j).cont, none⟩
def Logged (B : Books D) (z : GameState G) : Use G → Prop
  | .tag x late past e => x.a ∉ G.corrupt → ∃ root, B.nonces.lookup (x.n, x.t) = some root ∧ ∃ τ ∈ (if late then z.2.tags else z.1.tags),
      τ.1 = x.a ∧ τ.2.1 = up root ⟨if late then x.t.afterCommit else x.t, past⟩ ∧ τ.2.2 x.b = e
  | _ => True
def Signed' (did : MoulinMajority.Party G → Request (types G V) → Prop) (B : Books D) (τ : Tag G) : Prop := ∀ S key K ts msg past,
  τ.2.1 = ⟨.batch S key K, { request := (ts, msg) } :: past⟩ → ts ≠ [] → (τ.1, key) ∈ B.kept ∧ did τ.1 ⟨holding G V D.level (B.kept.map (·.2)) key, S, msg, .attempts ts⟩

structure Rel (did : MoulinMajority.Party G → Request (types G V) → Prop) (m : ℕ) (recs : Shares G) (mem : MoulinMajority.Party G → ℕ → Memory G) (I : Ideal G)
    (B : Books D) (z : GameState G) : Prop where
  (shown : I.shown = B.shown) (made : I.made = B.made) (kept : B.kept = recs.map fun y => (y.1, y.2.1))
  (keep : ∃ keep : KeyInfo → Bool, recs = z.2.stored.filter (keep ·.2.1)) (good : Good z)
  room : z.1.runs.length + min G.n 128 * m ≤ G.maxRuns ∧ leads z.1 + m ≤ G.maxBatches ∧ z.2.attemptsSpent + 32 * m ≤ G.maxAttempts
  tabs : ∀ x, I.tabs.lookup x = (B.nonces.lookup x).bind fun root => z.1.tables.lookup (ridOf x.2 root)
  full : ∀ x root, B.nonces.lookup x = some root → (I.tabs.lookup x).isSome
  below : ∀ x root j c, B.nonces.lookup x = some root → root j = .inl c → c < z.1.runs.length
  once : ∀ x root j x' root' j' c, B.nonces.lookup x = some root → B.nonces.lookup x' = some root' → root j = .inl c → root' j' = .inl c →
    x = x' ∧ j = j'
  fresh : ∀ n t root, B.nonces.lookup (n, t) = some root → ∀ j ∈ t.parties, j ∉ G.corrupt → (z.2.share t j).isSome →
    ∃ c, root j = .inl c ∧ ((∀ b ∈ B.book j n, b.t ≠ t) → z.1.runs[c]? = some (freshRun j t))
  party : ∀ i n, B.book i n = none ∧ mem i n = {} ∨ ∃ b, B.book i n = some b ∧ Party I B z i n (mem i n) b
  logged : ∀ x ∈ B.made, Logged B z x
  signed : ∀ τ ∈ z.2.tags, Signed' did B τ
  apart : ∀ i n b k p i' n' b' k' p', B.book i n = some b → b.phases k = some p → B.book i' n' = some b' → b'.phases k' = some p' →
    p.no = p'.no → (i, n, k) = (i', n', k')
variable {did did' : MoulinMajority.Party G → Request (types G V) → Prop} {a a' : ℕ} {recs : Shares G} {mem : MoulinMajority.Party G → ℕ → Memory G} {I : Ideal G}
  {B : Books D} {z z' : GameState G} {i : MoulinMajority.Party G} {n : ℕ}
theorem Rel.mono (h : Rel did a recs mem I B z) (u : ∀ j r, did j r → did' j r) (ha : a' ≤ a) : Rel did' a' recs mem I B z :=
  { h with room := by have := h.room; have := Nat.mul_le_mul_left (min G.n 128) ha; omega, signed := fun τ m S key K ts msg past e n =>
    (h.signed τ m S key K ts msg past e n).imp_right (u _ _) }
theorem Rel.lt (h : Rel did a recs mem I B z) {b k p} (e : B.book i n = some b) (e' : b.phases k = some p) : p.no < z.2.runs.length := by
  obtain ⟨u, -⟩ | ⟨b', u, -, -, -, _, _, _, _, -, -, -, -, -, -, -, -, -, -, ph⟩ := h.party i n
  · rw [u] at e; cases e
  cases u.symm.trans e
  obtain ⟨-, v⟩ | ⟨_, p', _, -, v, w, -⟩ := ph k
  · rw [v] at e'; cases e'
  · cases v.symm.trans e'; exact (List.getElem?_eq_some_iff.1 w).1
theorem Rel.frame (h : Rel did a recs mem I B z) {m : Memory G} {b : Book G} {made : List (Use G)} (good : Good z') (met : z'.2.attemptsSpent + 32 * a' ≤ G.maxAttempts)
    (ha : a' ≤ a) (ld : leads z'.1 ≤ leads z.1) (tables : z'.1.tables = z.1.tables) (rs : z'.2.stored = z.2.stored) (len : z'.1.runs.length = z.1.runs.length)
    (early : ∀ e ≠ b.batch.no, z'.1.runs[e]? = z.1.runs[e]?)
    (late : ∀ e < z.2.runs.length, (∀ k p, b.phases k = some p → p.no ≠ e) → z'.2.runs[e]? = z.2.runs[e]?)
    (tags : z.1.tags ⊆ z'.1.tags) (tags' : z.2.tags ⊆ z'.2.tags) (party : Party I B z' i n m b) (new : ∀ x ∈ made, Logged B z' x)
    (signed : ∀ τ ∈ z'.2.tags, Signed' did' B τ) (task : ∀ b₀ ∈ B.book i n, b₀.t = b.t)
    (old : ∀ k p, b.phases k = some p → z.2.runs.length ≤ p.no ∨ ∃ b₀ p₀, B.book i n = some b₀ ∧ b₀.phases k = some p₀ ∧ p₀.no = p.no)
    (inj : ∀ k p k' p', b.phases k = some p → b.phases k' = some p' → z.2.runs.length ≤ p.no → p.no = p'.no → k = k') :
    Rel did' a' recs (update mem i (update (mem i) n m)) { I with made := made ++ I.made } (B.set i n b made) z' := by
  have at' (j n') (u : (j, n') ≠ (i, n)) : (B.set i n b made).book j n' = B.book j n' ∧ update mem i (update (mem i) n m) j n' = mem j n' := by
    by_cases e : j = i
    · subst e; have : n' ≠ n := fun c => u (by rw [c])
      simp [Books.set, update_of_ne this]
    · simp [Books.set, update_of_ne e]
  have here : (B.set i n b made).book i n = some b := by simp [Books.set]
  obtain ⟨-, -, -, _, _, root, _, -, rt, -, no, -⟩ := id party
  have other {j n' b' k p} (u : (j, n') ≠ (i, n)) (e : B.book j n' = some b') (e' : b'.phases k = some p) {k' p'} (v : b.phases k' = some p') :
      p'.no ≠ p.no := fun w => by
    rcases old k' p' v with x | ⟨b₀, p₀, x₁, x₂, x₃⟩
    · have := h.lt e e'; omega
    · have := h.apart _ _ _ _ _ _ _ _ _ _ e e' x₁ x₂ (by omega)
      exact u (by cases this; rfl)
  refine ⟨h.shown, congrArg (made ++ ·) h.made, h.kept, rs ▸ h.keep, good, by have := h.room; have := Nat.mul_le_mul_left (min G.n 128) ha; omega, tables ▸ h.tabs, h.full,
    len ▸ h.below, h.once, fun n' t root' e j m u v => ?_, fun j n' => ?_, fun x m => ?_, signed, fun j n' b₁ k p j' n'' b₂ k' p' e₁ e₂ e₃ e₄ e => ?_⟩
  · obtain ⟨c, e₁, e₂⟩ := h.fresh n' t root' e j m u (by simpa only [State.share, rs] using v)
    refine ⟨c, e₁, fun w => ?_⟩
    have ne : ¬ ((n', t) = (n, b.t) ∧ j = i) := fun ⟨x, y⟩ => by cases x; cases y; exact w b here rfl
    rw [early c fun x => ne (h.once _ _ _ _ _ _ _ e rt e₁ (x ▸ no))]
    refine e₂ fun b₀ x => ?_
    by_cases y : (j, n') = (i, n)
    · cases y; rw [task b₀ x]; exact w b here
    · exact w b₀ ((at' j n' y).1.trans x)
  · by_cases y : (j, n') = (i, n)
    · cases y; exact .inr ⟨b, here, by rw [update_self, update_self]; exact party⟩
    rw [(at' j n' y).1, (at' j n' y).2]
    refine (h.party j n').imp_right fun ⟨b', e, p₁, p₂, p₃, x, x', root', T, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, q, ph⟩ =>
      ⟨b', e, p₁, p₂, p₃, x, x', root', T, q₁, q₂, q₃, q₄, ?_, q₆, q₇, q₈, q₉, q, fun k => (ph k).imp_right fun ⟨x, p, x', w₁, w₂, w₃, w₄⟩ =>
        ⟨x, p, x', w₁, w₂, (late _ (h.lt e w₂) fun k' p' v => other y e w₂ v).trans w₃, w₄⟩⟩
    refine (early _ fun x => y ?_).trans q₅
    obtain ⟨u, v⟩ := h.once _ _ _ _ _ _ _ q₂ rt q₄ (x ▸ no)
    rw [v, show n' = n from congrArg Prod.fst u]
  · rcases List.mem_append.1 m with m | m
    · cases x <;> exact new _ m
    cases x with
    | stream => trivial
    | tag x l past e =>
      intro u
      obtain ⟨root, e₁, τ, mτ, e₂⟩ := h.logged _ m u
      exact ⟨root, e₁, τ, by cases l; exacts [tags mτ, tags' mτ], e₂⟩
  · by_cases y : (j, n') = (i, n) <;> by_cases y' : (j', n'') = (i, n)
    · cases y; cases y'; cases here.symm.trans e₁; cases here.symm.trans e₃
      rcases old k p e₂ with x | ⟨b₀, p₀, x₁, x₂, x₃⟩
      · rw [inj _ _ _ _ e₂ e₄ x e]
      rcases old k' p' e₄ with x | ⟨b₁, p₁, y₁, y₂, y₃⟩
      · rw [inj _ _ _ _ e₄ e₂ x e.symm]
      · exact h.apart _ _ _ _ _ _ _ _ _ _ x₁ x₂ y₁ y₂ (by omega)
    · cases y; cases here.symm.trans e₁; exact (other y' ((at' _ _ y').1.symm.trans e₃) e₄ e₂ e).elim
    · cases y'; cases here.symm.trans e₃; exact (other y ((at' _ _ y).1.symm.trans e₁) e₂ e₄ e.symm).elim
    · exact h.apart _ _ _ _ _ _ _ _ _ _ ((at' _ _ y).1.symm.trans e₁) e₂ ((at' _ _ y').1.symm.trans e₃) e₄ e
end MoulinMajority.Sessions
