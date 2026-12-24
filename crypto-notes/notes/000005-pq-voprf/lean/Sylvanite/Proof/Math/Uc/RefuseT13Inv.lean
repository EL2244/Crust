import Sylvanite.Proof.Math.Uc.RefuseT13Ops
/-! The invariant that counts pairs against answered requests. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.T13
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F]
  [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {H : Q → A}

/-- The part of the books that the count depends on. -/
structure BV (F : Type) where
  keys : List (Option Bytes)
  held : List (Option Bytes)
  corrupt : List ℕ
  fs : List (Option (Bytes × Bytes × Bytes))
  answers : List (Triple × Bytes)
  tickets : ℕ → Bytes → ℕ
  own : List (Option (Bytes × ℕ))
  loads : ℕ
  number : List (Option ℕ)
  starts : ℕ
  known : List (Triple × F)
  short : Option (ℕ × Bytes)

def bv (b : Books F) : BV F :=
  ⟨b.f.keys, b.f.held, b.f.corrupt, b.f.sessions.map (·.map fun s => (s.ref, s.tag, s.req)), b.f.answers,
    b.f.tickets, b.own, b.loads, b.number, b.starts, b.known, b.short⟩

variable (S) in
def Served (a : List (Triple × Bytes)) (p : Triple) : Prop :=
  ∃ e ∈ a, (e.1.1, e.1.2.1, S.reqId e.1.2.2) = p

def core (e : Decoy) : ℕ × Bytes × Bytes × Bytes × List Bytes := (e.i, e.pk, e.tag, e.req, e.inputs)
def cores (l : List (Option Decoy)) := l.map (·.map core)

/-- The sessions under a key and tag whose honest response is known. -/
def paid (i : ℕ) (t : Bytes) (o : Option Decoy) : Bool :=
  o.any fun e => (e.i, e.tag) = (i, t) ∧ e.honest.isSome
def here (i : ℕ) (t : Bytes) (k : Triple × F) : Bool := (k.1.1, k.1.2.1) = (i, t)

variable (S) in
abbrev pre (e : Decoy) : Triple := (e.i, e.tag, S.reqId e.req)

variable (P bytes H) in
structure Cnt (b : BV F) (v : View S) : Prop where
  masters : ∀ e ∈ v.masters, e.2 ∈ S.master.support
  made : ∀ k, some k ∈ v.keys → Made S H k.1 k.2
  len₁ : v.sessions.length = v.started
  len₂ : v.sts.length = v.started
  given : v.given = []
  won : ∀ e ∈ v.won, Valid H v.keys e.1 e.2
  base : ∀ (j i : ℕ) pk t req xs, (cores v.sessions)[j]? = some (some (i, pk, t, req, xs)) →
    xs.length = S.nOut ∧ ∃ sk ck st l l', v.keys[i]? = some (some (sk, pk)) ∧
      Gives H (S.validate pk (some (S.ref sk))) (l, some ck) ∧ v.sts[j]? = some (some st) ∧
      Mem H (S.blind ck t xs) (l', some (req, st))
  forged : ∀ e, some e ∈ v.sessions → e.forged →
    e.honest.isSome ∧ ∀ x ∈ e.inputs, (v.won.lookup (e.i, e.tag, x)).isSome
  honest : ∀ e, some e ∈ v.sessions → ¬ e.forged → ∀ a, e.honest = some a → pre S e ∈ v.seen ∧
    ∃ sk pk req l, v.keys[e.i]? = some (some (sk, pk)) ∧ S.reqId req = S.reqId e.req ∧
      Mem H (S.blindEval sk e.tag req) (l, some a)
  keys : b.keys = v.keys.map (·.map fun k => S.ref k.1)
  uniq : ∀ (i j : ℕ) r, b.keys[i]? = some (some r) → b.keys[j]? = some (some r) → i = j
  ownLen : b.own.length = v.keys.length
  own : ∀ (i : ℕ) sk pk, v.keys[i]? = some (some (sk, pk)) → ∃ (k : ℕ), ∃ ck l, b.own[i]? = some (some (pk, k)) ∧
    v.cks[k]? = some (some ck) ∧ Gives H (S.validate pk (some (S.ref sk))) (l, some ck)
  loads : b.loads = v.cks.length
  starts : b.starts = v.started
  numLen : b.number.length = b.fs.length
  sess : ∀ (j : ℕ) r t req, b.fs[j]? = some (some (r, t, req)) → some r ∈ b.held ∧ ∃ j' : ℕ,
    b.number[j]? = some (some j') ∧ ∀ i : ℕ, b.keys[i]? = some (some r) →
      ∃ pk xs, (cores v.sessions)[j']? = some (some (i, pk, t, req, xs))
  waiting : ∀ e, some e ∈ v.sessions → e.honest.isSome → ¬ e.done → Served S b.answers (pre S e)
  served : ∀ p, Served S b.answers p → p ∈ v.seen ∨ ∃ e, some e ∈ v.sessions ∧ e.forged ∧ pre S e = p
  corrupt : v.corrupt ⊆ b.corrupt
  nodup : (b.known.map Prod.fst).Nodup
  known : ∀ k ∈ b.known, ∃ r, b.keys[k.1.1]? = some (some r) ∧
    Valid H v.keys k.1 (bytes (P.split (H (P.last (r, k.1.2.1, k.1.2.2, k.2)))).1)
  count : ∀ i t, i ∉ b.corrupt → S.nOut * v.cnt i t ≤
    b.tickets i t + b.known.countP (here i t) + S.nOut * v.sessions.countP (paid i t)
  short : ∀ i t, b.short = some (i, t) → i ∉ b.corrupt ∧ S.nOut * v.cnt i t <
    b.known.countP (here i t) + S.nOut * v.sessions.countP (paid i t)

theorem get_snoc {α} {l : List α} {a b : α} {i : ℕ} (h : l[i]? = some a) : (l ++ [b])[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

theorem of_snoc {α} {l : List α} {a b : α} {i : ℕ} (h : (l ++ [b])[i]? = some a) :
    l[i]? = some a ∨ (i = l.length ∧ a = b) := by
  rcases lt_trichotomy i l.length with c | rfl | c
  · exact .inl (by rwa [List.getElem?_append_left c] at h)
  · exact .inr ⟨rfl, by simpa [eq_comm] using h⟩
  · rw [List.getElem?_eq_none (by simpa using c)] at h; cases h

theorem Valid.snoc {ks : List (Option (S.SK × Bytes))} {p y k} (h : Valid H ks p y) :
    Valid H (ks ++ [k]) p y := by
  obtain ⟨sk, pk, l, a, b⟩ := h
  exact ⟨sk, pk, l, get_snoc a, b⟩

variable {b : BV F} {v : View S} (h : Cnt P bytes H b v) (hs : b.short = none)
include h

theorem Cnt.key {k : Option (S.SK × Bytes)} {ms : Log ℕ fun _ => Bytes} (hm : ∀ e ∈ ms, e.2 ∈ S.master.support) 
    {o : Option (Bytes × ℕ)} {cks : List (Option S.CK)} {n} (hn : n = cks.length) (hc : ∀ (i : ℕ) c, v.cks[i]? = some c → cks[i]? = some c)
    (hk : ∀ a ∈ k, Made S H a.1 a.2 ∧ some (S.ref a.1) ∉ b.keys ∧ some (S.ref a.1) ∉ b.held ∧
      ∃ (j : ℕ), ∃ ck l, o = some (a.2, j) ∧ cks[j]? = some (some ck) ∧
        Gives H (S.validate a.2 (some (S.ref a.1))) (l, some ck)) :
    Cnt P bytes H { b with keys := b.keys ++ [k.map fun k => S.ref k.1], own := b.own ++ [o], loads := n }
      { v with keys := v.keys ++ [k], masters := ms, cks := cks } :=
  { h with
    masters := hm
    made := fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      exacts [h.made a ha, (hk a (List.mem_singleton.1 ha).symm).1]
    won := fun e he => (h.won e he).snoc
    base := fun j i pk t req xs e => by
      obtain ⟨a, sk, ck, st, l, l', c, d⟩ := h.base j i pk t req xs e
      exact ⟨a, sk, ck, st, l, l', get_snoc c, d⟩
    honest := fun e he f a ha => by
      obtain ⟨z, sk, pk, req, l, c, d⟩ := h.honest e he f a ha
      exact ⟨z, sk, pk, req, l, get_snoc c, d⟩
    keys := by simp [h.keys]
    uniq := fun i j r e e' => by
      have new : ∀ i : ℕ, b.keys[i]? = some (some r) → some r ≠ k.map fun k => S.ref k.1 := fun i x y => by
        obtain ⟨a, z, z'⟩ := Option.map_eq_some_iff.1 y.symm
        exact (hk a z).2.1 (z' ▸ List.mem_of_getElem? x)
      rcases of_snoc e with x | ⟨x, x'⟩ <;> rcases of_snoc e' with y | ⟨y, y'⟩
      exacts [h.uniq i j r x y, absurd y' (new _ x), absurd x' (new _ y), x.trans y.symm]
    ownLen := by simp [h.ownLen]
    own := fun i sk pk e => by
      rcases of_snoc e with e | ⟨rfl, e₁⟩
      · obtain ⟨j, ck, l, a, c, d⟩ := h.own i sk pk e
        exact ⟨j, ck, l, get_snoc a, hc _ _ c, d⟩
      · obtain ⟨-, -, -, j, ck, l, rfl, c, d⟩ := hk _ e₁.symm
        exact ⟨j, ck, l, by simp [← h.ownLen], c, d⟩
    loads := hn
    sess := fun j r t req e => by
      obtain ⟨a, j', c, d⟩ := h.sess j r t req e
      refine ⟨a, j', c, fun i z => ?_⟩
      rcases of_snoc z with z | ⟨-, z⟩
      · exact d i z
      · obtain ⟨x, rfl, e'⟩ := Option.map_eq_some_iff.1 z.symm
        exact absurd (e' ▸ a) (hk x rfl).2.2.1
    known := fun k' hk' => by
      obtain ⟨r, a, c⟩ := h.known k' hk'
      exact ⟨r, get_snoc a, c.snoc⟩ }

include hs in
theorem Cnt.corrupt' {i c} (hc : c ⊆ i :: v.corrupt) :
    Cnt P bytes H { b with corrupt := i :: b.corrupt } { v with corrupt := c } :=
  { h with
    corrupt := List.Subset.trans hc (List.cons_subset_cons _ h.corrupt)
    count := fun j t e => h.count j t fun z => e (.tail _ z)
    short := fun _ _ e => nomatch hs.symm.trans e }

theorem Cnt.load {r} {cks : List (Option S.CK)} {n} (hn : n = cks.length) (hc : ∀ (i : ℕ) c, v.cks[i]? = some c → cks[i]? = some c) :
    Cnt P bytes H { b with held := b.held ++ [r], loads := n } { v with cks := cks } :=
  { h with
    own := fun i sk pk e => by
      obtain ⟨j, ck, l, a, c, d⟩ := h.own i sk pk e
      exact ⟨j, ck, l, a, hc _ _ c, d⟩
    loads := hn
    sess := fun j r t req e => by
      obtain ⟨a, c⟩ := h.sess j r t req e
      exact ⟨List.mem_append_left _ a, c⟩ }

theorem Cnt.start₀ : Cnt P bytes H { b with fs := b.fs ++ [none], number := b.number ++ [none] } v :=
  { h with
    numLen := by simp [h.numLen]
    sess := fun j r t req e => by
      rcases of_snoc e with e | ⟨-, e⟩
      · obtain ⟨a, j', c, d⟩ := h.sess j r t req e
        exact ⟨a, j', get_snoc c, d⟩
      · cases e }

theorem Cnt.start {r t} {req : Option Bytes} {o : Option Decoy} {st} (hr : some r ∈ b.held)
    (h₁ : ∀ q ∈ req, ∀ i : ℕ, b.keys[i]? = some (some r) → ∃ pk xs, o.map core = some (i, pk, t, q, xs))
    (h₂ : ∀ e ∈ o, e.honest = none ∧ e.forged = false ∧ e.inputs.length = S.nOut ∧
      ∃ sk ck st' l l', v.keys[e.i]? = some (some (sk, e.pk)) ∧
      Gives H (S.validate e.pk (some (S.ref sk))) (l, some ck) ∧ st = some st' ∧
      Mem H (S.blind ck e.tag e.inputs) (l', some (e.req, st'))) :
    Cnt P bytes H { b with
        fs := b.fs ++ [req.map (r, t, ·)], number := b.number ++ [some b.starts], starts := b.starts + 1 }
      { v with sessions := v.sessions ++ [o], started := v.started + 1, sts := v.sts ++ [st] } := by
  have cs : cores (v.sessions ++ [o]) = cores v.sessions ++ [o.map core] := by simp [cores]
  have cl : (cores v.sessions).length = v.started := by simp [cores, h.len₁]
  have old : ∀ e, some e ∈ v.sessions ++ [o] → some e ∈ v.sessions ∨ (e.honest = none ∧ e.forged = false) :=
    fun e he => (List.mem_append.1 he).imp_right fun z =>
      have := h₂ e (List.mem_singleton.1 z).symm; ⟨this.1, this.2.1⟩
  have np : ∀ i t, (v.sessions ++ [o]).countP (paid i t) = v.sessions.countP (paid i t) := fun i t => by
    cases o with
    | none => simp [paid]
    | some e => simp [paid, (h₂ e rfl).1]
  exact { h with
    len₁ := by simp [h.len₁]
    len₂ := by simp [h.len₂]
    base := fun j i pk t req xs e => by
      rw [cs] at e
      rcases of_snoc e with e | ⟨rfl, e₁⟩
      · obtain ⟨a, sk, ck, st, l, l', c, d, f, g⟩ := h.base j i pk t req xs e
        exact ⟨a, sk, ck, st, l, l', c, d, get_snoc f, g⟩
      · obtain ⟨x, rfl, e'⟩ := Option.map_eq_some_iff.1 e₁.symm
        cases e'
        obtain ⟨-, -, a, sk, ck, st, l, l', c, d, rfl, g⟩ := h₂ x rfl
        exact ⟨a, sk, ck, st, l, l', c, d, by simp [cl, ← h.len₂], g⟩
    forged := fun e he f => (old e he).elim (h.forged e · f) fun z => by simp [z.2] at f
    honest := fun e he f a ha => (old e he).elim (h.honest e · f a ha) fun z => by simp [z.1] at ha
    starts := by simp [h.starts]
    numLen := by simp [h.numLen]
    sess := fun j r t q e => by
      rw [cs]
      rcases of_snoc e with e | ⟨rfl, e₁⟩
      · obtain ⟨a, j', c, d⟩ := h.sess j r t q e
        exact ⟨a, j', get_snoc c, fun i z => (d i z).imp fun _ => .imp fun _ => get_snoc⟩
      · obtain ⟨x, rfl, e'⟩ := Option.map_eq_some_iff.1 e₁.symm
        cases e'
        refine ⟨hr, b.starts, by simp [← h.numLen], fun i z => ?_⟩
        obtain ⟨pk, xs, y⟩ := h₁ _ rfl i z
        exact ⟨pk, xs, by simp [h.starts, ← cl, y]⟩
    waiting := fun e he f => (old e he).elim (h.waiting e · f) fun z => by simp [z.1] at f
    served := fun p hp => (h.served p hp).imp_right fun ⟨e, a, c⟩ => ⟨e, List.mem_append_left _ a, c⟩
    count := fun i t => by rw [np]; exact h.count i t
    short := fun i t => by rw [np]; exact h.short i t }

omit h in
theorem Served.cons {a : List (Triple × Bytes)} {p x} (h : Served S a p) : Served S (x :: a) p :=
  h.imp fun _ z => ⟨.tail _ z.1, z.2⟩

/-- An answer from a forged session. -/
theorem Cnt.again {i t req a} {tk : ℕ → Bytes → ℕ} (ht : ∀ j u, b.tickets j u ≤ tk j u)
    (he : ∃ e, some e ∈ v.sessions ∧ e.is S i t req ∧ e.forged) :
    Cnt P bytes H { b with answers := ((i, t, req), a) :: b.answers, tickets := tk } v :=
  { h with
    waiting := fun e x y z => (h.waiting e x y z).cons
    served := fun p ⟨x, hx, y⟩ => by
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨e, c, d, f⟩ := he
        exact .inr ⟨e, c, f, (of_decide_eq_true d).trans y⟩
      · exact h.served p ⟨x, hx, y⟩
    count := fun j u e => (h.count j u e).trans (by have := ht j u; dsimp only; omega) }

/-- The environment finds a symbol. -/
theorem Cnt.found {p : Triple} {x r sh} {tk : ℕ → Bytes → ℕ}
    (hp : b.known.lookup p = none) (hr : b.keys[p.1]? = some (some r))
    (hv : Valid H v.keys p (bytes (P.split (H (P.last (r, p.2.1, p.2.2, x)))).1))
    (ht : ∀ j u, j ∉ b.corrupt → b.tickets j u ≤ tk j u + if (p.1, p.2.1) = (j, u) then 1 else 0)
    (hsh : ∀ j u, sh = some (j, u) → (p.1, p.2.1) = (j, u) ∧ j ∉ b.corrupt ∧ b.tickets j u < 1) :
    Cnt P bytes H { b with tickets := tk, known := (p, x) :: b.known, short := sh } v :=
  { h with
    nodup := List.nodup_cons.2 ⟨fun z => by
      obtain ⟨⟨_, y⟩, c, rfl⟩ := List.mem_map.1 z
      simpa using List.lookup_eq_none_iff.1 hp _ c, h.nodup⟩
    known := fun k hk => (List.mem_cons.1 hk).elim (fun e => by subst e; exact ⟨r, hr, hv⟩) (h.known k)
    count := fun j u e => by
      have := h.count j u e; have := ht j u e
      simp only [List.countP_cons, here, decide_eq_true_eq] at *; omega
    short := fun j u e => by
      obtain ⟨c, d, f⟩ := hsh j u e
      have := h.count j u d
      simp only [List.countP_cons, here, decide_eq_true_eq, c, if_true] at *
      exact ⟨d, by omega⟩ }

omit h in
theorem countP_map_le {α} {p : α → Bool} {f : α → α} (hf : ∀ a, p a → p (f a)) (l : List α) :
    l.countP p ≤ (l.map f).countP p ∧
      ((∃ a ∈ l, ¬ p a ∧ p (f a)) → l.countP p + 1 ≤ (l.map f).countP p) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := hf a
    simp only [List.map_cons, List.countP_cons, List.mem_cons, exists_eq_or_imp]
    refine ⟨by split_ifs <;> simp_all; omega, ?_⟩
    rintro (⟨x, y⟩ | z)
    · rw [if_neg x, if_pos y]; have := ih.1; omega
    · have := ih.2 z; split_ifs <;> simp_all

omit h in
theorem mem_of_cores {l : List (Option Decoy)} {j : ℕ} {c} (e : (cores l)[j]? = some (some c)) :
    ∃ x, l[j]? = some (some x) ∧ core x = c := by
  simpa [cores] using e

include hs in
/-- An answer of the server. -/
theorem Cnt.eval {i t req a sk pk l} {tk : ℕ → Bytes → ℕ} (ht : ∀ j u, b.tickets j u ≤ tk j u)
    (hg : Served S b.answers (i, t, S.reqId req) ∨ (∃ (j : ℕ), ∃ r q, b.keys[i]? = some (some r) ∧
      b.fs[j]? = some (some (r, t, q)) ∧ S.reqId q = S.reqId req) ∨ b.tickets i t + S.nOut ≤ tk i t)
    (hf : ∀ e, some e ∈ v.sessions → e.is S i t req → ¬ e.forged)
    (hk : v.keys[i]? = some (some (sk, pk))) (hm : Mem H (S.blindEval sk t req) (l, some a)) :
    Cnt P bytes H { b with answers := ((i, t, req), a) :: b.answers, tickets := tk }
      { v.answer (i, t, S.reqId req) with sessions := v.sessions.map (mark S i t req a) } := by
  have cs : cores (v.sessions.map (mark S i t req a)) = cores v.sessions := by
    simp only [cores, List.map_map]
    refine List.map_congr_left fun o _ => ?_
    cases o with
    | none => rfl
    | some e => simp only [Function.comp, mark, Option.map_some]; split_ifs <;> rfl
  have old : ∀ e, some e ∈ v.sessions.map (mark S i t req a) → (some e ∈ v.sessions ∧ ¬ e.is S i t req) ∨
      ∃ x, some x ∈ v.sessions ∧ x.is S i t req ∧ e = { x with honest := some a } := fun e he => by
    obtain ⟨o, ho, z⟩ := List.mem_map.1 he
    obtain ⟨x, rfl, y⟩ := Option.map_eq_some_iff.1 z
    by_cases c : x.is S i t req
    · exact .inr ⟨x, ho, c, y.symm.trans (if_pos c)⟩
    · exact .inl ((y.symm.trans (if_neg c)) ▸ ⟨ho, c⟩)
  have sn : ∀ p ∈ v.seen, p ∈ (v.answer (i, t, S.reqId req)).seen := fun p hp => by
    simp only [View.answer]; split_ifs <;> simp [hp]
  have sn' : (i, t, S.reqId req) ∈ (v.answer (i, t, S.reqId req)).seen := by
    simp only [View.answer]; split_ifs <;> simp [*]
  have up := fun j u => countP_map_le (p := paid j u) (f := mark S i t req a) (fun o ho => by
    cases o with
    | none => exact ho
    | some e => simp only [mark, Option.map_some]; split_ifs <;> simp_all [paid]) v.sessions
  exact { h with
    len₁ := (List.length_map _).trans h.len₁
    base := cs ▸ h.base
    sess := cs ▸ h.sess
    forged := fun e he f => by
      rcases old e he with z | ⟨x, y, z, rfl⟩
      exacts [h.forged e z.1 f, absurd f (hf x y z)]
    honest := fun e he f c hc => by
      rcases old e he with z | ⟨x, y, z, rfl⟩
      · exact (h.honest e z.1 f c hc).imp_left (sn _)
      · have z := of_decide_eq_true z
        cases hc
        simp only [Prod.mk.injEq] at z
        exact ⟨by simpa [pre, z] using sn', sk, pk, req, l, z.1 ▸ hk, z.2.2.symm, z.2.1 ▸ hm⟩
    waiting := fun e he x y => by
      rcases old e he with z | ⟨x, y, z, rfl⟩
      exacts [(h.waiting e z.1 x y).cons, ⟨_, .head _, (of_decide_eq_true z).symm⟩]
    served := fun p ⟨x, hx, y⟩ => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .inl (y ▸ sn')
      · refine (h.served p ⟨x, hx, y⟩).imp (sn _) fun ⟨e, c, d, f⟩ => ⟨e, List.mem_map.2 ⟨_, c, ?_⟩, d, f⟩
        simp only [mark, Option.map_some, if_neg fun z => hf e c z d]
    count := fun j u e => by
      have c := h.count j u e
      have := ht j u
      have m := Nat.mul_le_mul_left S.nOut (up j u).1
      simp only [View.answer]
      split_ifs with z
      swap
      · simp only [add_zero]; omega
      obtain ⟨z, z'⟩ := z
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj z'
      rcases hg with g | ⟨k, r, q, g₁, g₂, g₃⟩ | g
      · rcases h.served _ g with g | ⟨x, g₁, g₂, g₃⟩
        exacts [absurd g z, absurd g₂ (hf x g₁ (decide_eq_true g₃))]
      · obtain ⟨-, j', -, g⟩ := h.sess k r u q g₂
        obtain ⟨pk', xs, g⟩ := g j g₁
        obtain ⟨x, g, g'⟩ := mem_of_cores g
        simp only [core, Prod.mk.injEq] at g'
        have xi : x.is S j u req := decide_eq_true (by simp [g', g₃])
        have xm := List.mem_of_getElem? g
        have xh : x.honest = none := Option.eq_none_iff_forall_ne_some.2 fun c hc =>
          z ((of_decide_eq_true xi : pre S x = _) ▸ (h.honest x xm (hf x xm xi) c hc).1)
        have := Nat.mul_le_mul_left S.nOut ((up j u).2 ⟨_, xm, by simp [paid, xh], by simp [paid, mark, xi, g']⟩)
        simp only [Nat.mul_add, Nat.mul_one] at *; omega
      · simp only [Nat.mul_add, Nat.mul_one]; omega
    short := fun _ _ e => nomatch hs.symm.trans e }

omit h in
theorem set_facts {α} {l : List α} {j : ℕ} {a c : α} (e : l[j]? = some a) (p : α → Bool) :
    (l.set j c).countP p + (if p a then 1 else 0) = l.countP p + (if p c then 1 else 0) ∧
      (∀ x ∈ l, x ∈ l.set j c ∨ x = a) ∧ c ∈ l.set j c := by
  induction l generalizing j with
  | nil => simp at e
  | cons x l ih =>
    cases j with
    | zero =>
      cases e
      simp only [List.set_cons_zero, List.countP_cons, List.mem_cons]
      exact ⟨by omega, by tauto, by simp⟩
    | succ j =>
      obtain ⟨u, w, z⟩ := ih (j := j) e
      simp only [List.set_cons_succ, List.countP_cons, List.mem_cons]
      exact ⟨by omega, fun y hy => by have := w y; tauto, .inr z⟩

/-- A session under an honest key ends. -/
theorem Cnt.close {j : ℕ} {e e' : Decoy} {won seen sh} {cnt tk : ℕ → Bytes → ℕ}
    (he : v.sessions[j]? = some (some e)) (hc : core e' = core e) (hd : e'.done)
    (hf : e.forged → e'.forged) (hw : ∀ x ∈ won, Valid H v.keys x.1 x.2)
    (hf' : e'.forged → e'.honest.isSome ∧
      ∀ x ∈ e'.inputs, ((won ++ v.won).lookup (e'.i, e'.tag, x)).isSome)
    (hs : ∀ p ∈ v.seen, p ∈ seen)
    (hh : ¬ e'.forged → ∀ a, e'.honest = some a → pre S e' ∈ seen ∧
      ∃ sk pk req l, v.keys[e'.i]? = some (some (sk, pk)) ∧ S.reqId req = S.reqId e'.req ∧
        Mem H (S.blindEval sk e'.tag req) (l, some a))
    (hn : ∀ i t N, N + (if paid i t (some e) then 1 else 0) =
        v.sessions.countP (paid i t) + (if paid i t (some e') then 1 else 0) →
      (i ∉ b.corrupt → S.nOut * cnt i t ≤ tk i t + b.known.countP (here i t) + S.nOut * N) ∧
      (sh = some (i, t) → i ∉ b.corrupt ∧ S.nOut * cnt i t < b.known.countP (here i t) + S.nOut * N)) :
    Cnt P bytes H { b with tickets := tk, short := sh }
      { v with sessions := v.sessions.set j (some e'), won := won ++ v.won, seen := seen, cnt := cnt } := by
  have cs : cores (v.sessions.set j (some e')) = cores v.sessions := by
    simp only [cores, List.map_set, Option.map_some, hc]
    obtain ⟨a, z⟩ := List.getElem?_eq_some_iff.1 he
    refine List.ext_getElem? fun k => ?_
    rw [List.getElem?_set]
    split_ifs with c c'
    · subst c; simp [he]
    · simp at c'; omega
    · rfl
  have old : ∀ x, some x ∈ v.sessions.set j (some e') → some x ∈ v.sessions ∨ x = e' := fun x hx =>
    (List.mem_or_eq_of_mem_set hx).imp_right Option.some.inj
  have lk : ∀ p, (v.won.lookup p).isSome → ((won ++ v.won).lookup p).isSome := fun p hp => by
    rw [List.lookup_append]; cases won.lookup p <;> simp [hp]
  exact { h with
    len₁ := by simpa using h.len₁
    base := cs ▸ h.base
    sess := cs ▸ h.sess
    won := fun x hx => (List.mem_append.1 hx).elim (hw x) (h.won x)
    forged := fun x hx f => by
      rcases old x hx with z | rfl
      exacts [(h.forged x z f).imp_right fun y a c => lk _ (y a c), hf' f]
    honest := fun x hx f a ha => by
      rcases old x hx with z | rfl
      exacts [(h.honest x z f a ha).imp_left (hs _), hh f a ha]
    waiting := fun x hx y z => by
      rcases old x hx with w | rfl
      exacts [h.waiting x w y z, absurd hd z]
    served := fun p hp => (h.served p hp).imp (hs _) fun ⟨x, y, z, w⟩ => by
      obtain ⟨-, u, u'⟩ := set_facts (c := some e') he fun _ => true
      rcases u _ y with u | u
      · exact ⟨x, u, z, w⟩
      · cases u
        simp only [core, Prod.mk.injEq] at hc
        exact ⟨e', u', hf z, by simpa [pre, hc] using w⟩
    count := fun i t => (hn i t _ (set_facts he _).1).1
    short := fun i t => (hn i t _ (set_facts he _).1).2 }

end Sylvanite.Final.Uc.T13
