import Consensus.Proof.Log
import Consensus.Proof.Standard
import Fips204.Main
/-! # A launch on honest keys

The claims on forks speak of trusted headers, so they need a first term with few faulty members. Here an adversary draws
N honest keys, launches a genesis that lists them, and drives one honest view. On every suite, ML-DSA-65 among them, the
first term has few faulty members, and the block of that view is trusted unless the suite itself failed. -/
noncomputable section
namespace Consensus.Witness.Launch
open Common Classical Finset

/-- Makes the calls in order and goes on with their replies. -/
def asks : List Call → (List (Option Bytes) → Adversary) → Adversary
  | [], k => k []
  | c :: cs, k => .ask c fun r => asks cs fun rs => k (r :: rs)
/-- The bytes of reply j, or the empty string. -/
def reply (rs : List (Option Bytes)) (j : ℕ) : Bytes := rs[j]?.join.getD []
def zero : Digest := .replicate 48 0

variable (G : Setting) (N : ℕ)
/-- The first term: member j has the number j as its identity and lists the key of reply j. -/
def first (rs : List (Option Bytes)) : Term :=
  let K : Committee := (List.range N).map fun j => ⟨⟨be 48 j, length_be _ _⟩, reply rs j⟩
  ⟨⟨0, zero, zero, K.digest (S G), zero⟩, K⟩
/-- The block of height 1, and its proposal in view 1 of epoch 0. -/
def block (T : Term) : Header := ⟨1, T.domain (S G), T.domain (S G), zero, zero⟩
def proposal (T : Term) : Proposal := ⟨0, 1, 0, (digest (S G) (block G T)).1⟩
/-- Each member votes with its own key, and the replies form a list. -/
def votes (T : Term) (s : Subject) (lists : List (Subject × Cert)) : List Call :=
  (List.range N).map fun j => .vote j T j s ⟨block G T, T.turn, lists⟩
def listOf (rs : List (Option Bytes)) : Cert := (List.range N).map fun j => (j, reply rs j)
/-- Draws N keys, launches a genesis that lists them, and goes on. -/
def launch (k : Term → Adversary) : Adversary :=
  asks (List.replicate N .draw) fun rs => .ask (.launch (first G N rs).turn) fun _ => k (first G N rs)
/-- All members notarize and finalize the block, and a node accepts it. -/
def view (T : Term) : Adversary :=
  asks (votes G N T (.notarize (proposal G T)) []) fun rs =>
    asks (votes G N T (.finalize (proposal G T)) [(.notarize (proposal G T), listOf N rs)]) fun rs' =>
      .ask (.accept T (block G T) (.finalized 0 1 0 (listOf N rs'))) fun _ => .ret ()

/-- The suite failed: a drawn key has the wrong length, a committee has the digest zero, or an honest key gave no valid
signature on a vote. -/
def Failed (log : Log) : Prop :=
  (∃ pk ∈ keys log, pk.length ≠ G.keyLen) ∨
  (∃ (g : Header) (K : Committee), Did log (.launch g) ∧ g.next = K.digest (S G) ∧ ¬ g.IsTurn) ∨
  ∃ i T j s g r, (Call.vote i T j s g, r) ∈ log ∧ ¬ ∃ sig, r = some sig ∧ Signs (S G) T j s sig
/-- A suite that never fails so: keys have their length, signers answer with valid signatures, and no committee has the
digest zero. Keys need not be distinct. -/
def Correct (S : Suite) : Prop :=
  (∀ k ∈ S.keygen.support, k.1.length = S.keyLen ∧
    ∀ m, ∀ r ∈ (S.sign k.2 m).support, ∃ sig, r = some sig ∧ S.verify k.1 m sig) ∧
  ∀ K : Committee, K.digest S ≠ zero
/-- A header other than genesis is trusted. -/
def Passed (log : Log) : Prop := ∃ h, Trusted log h ∧ ¬ Did log (.launch h)

/-! ## One call, and calls in order -/

variable {G N} {n : ℕ} {Q : (Unit × Log) × Store → Prop}
/-- The adversary A, run from a log and a state of the store. -/
abbrev From (G : Setting) (n : ℕ) (A : Adversary) (log : Log) (st : Store) : Closed ((Unit × Log) × Store) :=
  (A.serve (answer G) log).serve (store (S G) n) st

theorem play_of {A : Adversary} {P : Log → Prop} (h : Leaves (fun r => P r.1.2) (From G n A [] ([], []))) :
    Leaves P (play G n A) := by
  unfold play run
  rw [map_eq, map_eq, serve_bind]
  exact leaves_bind (P := fun r : Log × Store => P r.1) (leaves_bind h fun _ hr => hr) fun _ hr => hr

theorem ask_of {c : Call} {k : Option Bytes → Adversary} {log : Log} {st : Store}
    {P : (Option Bytes × Log) × Store → Prop} (h : Leaves P ((answer G c log).serve (store (S G) n) st))
    (hk : ∀ r, P r → Leaves Q (From G n (k r.1.1) r.1.2 r.2)) : Leaves Q (From G n (.ask c k) log st) := by
  unfold From
  rw [serve_ask, serve_bind]
  exact leaves_bind h hk

theorem answer_pass {c : Call} {log : Log} (h : Allowed G log c) (st : Store) :
    Leaves (fun r => r.1.2 = (c, r.1.1) :: log) ((answer G c log).serve (store (S G) n) st) := by
  simp only [answer, h, if_true, bind_eq, pure_eq, serve_bind]
  exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl

theorem answer_grows (c : Call) (log : Log) (st : Store) :
    Leaves (fun r => log <:+ r.1.2) ((answer G c log).serve (store (S G) n) st) := by
  by_cases h : Allowed G log c
  · exact leaves_mono (answer_pass h st) fun r hr => hr ▸ List.suffix_cons _ _
  · simp only [answer, h, if_false, pure_eq, serve_ret]
    exact List.suffix_refl _

theorem Failed.mono {log log' : Log} (h : Failed G log) (e : log <:+ log') : Failed G log' := by
  rcases h with ⟨pk, h1, h2⟩ | ⟨g, K, h1, h2⟩ | ⟨i, T, j, s, g, r, h1, h2⟩
  · exact .inl ⟨pk, (keys_prefix e).subset h1, h2⟩
  · exact .inr (.inl ⟨g, K, h1.mono e, h2⟩)
  · exact .inr (.inr ⟨i, T, j, s, g, r, e.subset h1, h2⟩)

/-- A failure stays in the log. -/
theorem failed_stays (A : Adversary) {log : Log} (h : Failed G log) (st : Store) :
    Leaves (fun r => Passed r.1.2 ∨ Failed G r.1.2) (From G n A log st) :=
  leaves_mono (leaves_serve₂ (I := fun log _ => Failed G log)
    (fun c l t hl => leaves_mono (answer_grows c l t) fun _ hr => hl.mono hr) A log st h) fun _ hr => .inr hr

theorem asks_of {J : Log → Prop} (cs : List Call) (k : List (Option Bytes) → Adversary) (log : Log) (st : Store)
    (hJ : J log) (step : ∀ c ∈ cs, ∀ l, J l → Allowed G l c ∧ ∀ r, J ((c, r) :: l))
    (hk : ∀ rs l t, rs.length = cs.length → J l → (∀ x ∈ cs.zip rs, x ∈ l) → Leaves Q (From G n (k rs) l t)) :
    Leaves Q (From G n (asks cs k) log st) := by
  induction cs generalizing k log st J with
  | nil => exact hk [] log st rfl hJ (by simp)
  | cons c cs ih =>
    refine ask_of (answer_pass (step c (by simp) log hJ).1 st) fun r hr => ?_
    rw [hr]
    refine ih (J := fun l => J l ∧ (c, r.1.1) ∈ l) _ _ _ ⟨(step c (by simp) log hJ).2 _, by simp⟩
      (fun c' hc' l hl => ⟨(step c' (by simp [hc']) l hl.1).1, fun r' =>
        ⟨(step c' (by simp [hc']) l hl.1).2 r', List.mem_cons_of_mem _ hl.2⟩⟩) fun rs l t h1 h2 h3 => ?_
    refine hk (r.1.1 :: rs) l t (by simp [h1]) h2.1 fun x hx => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h2.2
    · exact h3 x hx

theorem keys_cons_draw (pk : Bytes) (log : Log) : keys ((.draw, some pk) :: log) = keys log ++ [pk] := by
  simp [keys]

theorem draws_of (m : ℕ) (k : List (Option Bytes) → Adversary) (log : Log) (st : Store) (hn : st.1.length + m ≤ n)
    (hl : ∀ x ∈ log, x.1 = .draw)
    (hk : ∀ (pks : List Bytes) l t, pks.length = m → keys l = keys log ++ pks → (∀ x ∈ l, x.1 = .draw) →
      Leaves Q (From G n (k (pks.map some)) l t)) : Leaves Q (From G n (asks (List.replicate m .draw) k) log st) := by
  induction m generalizing k log st with
  | zero => exact hk [] log st rfl (by simp) hl
  | succ m ih =>
    obtain ⟨ks, tr⟩ := st
    have hlt : ks.length < n := by simp only at hn; omega
    refine ask_of (P := fun r => ∃ x : Bytes × Bytes, r = ((some x.1, (.draw, some x.1) :: log), ks ++ [x], .draw :: tr))
      ?_ ?_
    · have e : answer G .draw log = .ask .draw fun r => .ret (r, (.draw, r) :: log) := if_pos trivial
      rw [e, serve_ask]
      simp only [store, hlt, if_true]
      exact fun x => ⟨x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      refine ih _ _ _ (by simp only [List.length_append, List.length_singleton] at hn ⊢; omega)
        (fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; exacts [rfl, hl y hy]) fun pks l t h1 h2 h3 => ?_
      exact hk (x.1 :: pks) l t (by simp [h1]) (by rw [h2, keys_cons_draw]; simp) h3

/-! ## The state after the launch -/

/-- The keys are the N drawn ones, genesis is launched, and each call is one of the script's. -/
structure Base (G : Setting) (N : ℕ) (pks : List Bytes) (log : Log) : Prop where
  size : pks.length = N
  keys : keys log = pks
  launched : Did log (.launch (first G N (pks.map some)).turn)
  calls : ∀ x ∈ log, x.1 = .draw ∨ x.1 = .launch (first G N (pks.map some)).turn ∨ (∃ T h why, x.1 = .accept T h why) ∨
    ∃ i T j g, x.1 = .vote i T j (.notarize (proposal G (first G N (pks.map some)))) g ∨
      x.1 = .vote i T j (.finalize (proposal G (first G N (pks.map some)))) g

variable {pks : List Bytes} {log : Log}
theorem size_first (rs : List (Option Bytes)) : (first G N rs).size = N := by simp [first, Term.size]
theorem seat_first (rs : List (Option Bytes)) {j : ℕ} (hj : j < N) :
    (first G N rs).seats[j]? = some ⟨⟨be 48 j, length_be _ _⟩, reply rs j⟩ := by simp [first, hj]
theorem Base.holds (b : Base G N pks log) {j : ℕ} (hj : j < N) : Holds log (first G N (pks.map some)) j j := by
  refine ⟨_, seat_first _ hj, ?_⟩
  have : j < pks.length := b.size ▸ hj
  simp [b.keys, reply, this]
theorem Base.live (b : Base G N pks log) {j : ℕ} (hj : j < N) : Live log j := by
  refine ⟨by rw [b.keys, b.size]; exact hj, fun ⟨r, hr⟩ => ?_⟩
  simpa using b.calls _ hr
theorem Base.good (b : Base G N pks log) {j : ℕ} (hj : j < N) (e : U64) :
    Holds log (first G N (pks.map some)) j j ∧ ¬ Did log (.corrupt j) ∧ ¬ Twice log (first G N (pks.map some)) e j j := by
  refine ⟨b.holds hj, fun ⟨r, hr⟩ => by simpa using b.calls _ hr, ?_⟩
  rintro ⟨s, s', g, g', hx, ⟨r, hr⟩, ⟨r', hr'⟩⟩
  have sub : ∀ {i T j s g r}, (Call.vote i T j s g, r) ∈ log → s = .notarize (proposal G (first G N (pks.map some))) ∨
      s = .finalize (proposal G (first G N (pks.map some))) := fun h => by
    rcases b.calls _ h with h | h | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h | h⟩ <;> cases h
    exacts [.inl rfl, .inr rfl]
  rcases sub hr with rfl | rfl <;> rcases sub hr' with rfl | rfl <;> simp [Conflict] at hx
theorem Base.few (b : Base G N pks log) : Few log (first G N (pks.map some)) := fun e => by
  rw [size_first, filter_false_of_mem fun j hj => not_not.2 ⟨j, b.good (mem_range.1 hj) e⟩]
  exact Nat.zero_le _
theorem Base.cons (b : Base G N pks log) {c : Call} (r : Option Bytes)
    (hc : (∃ T h why, c = .accept T h why) ∨
      ∃ i T j g, c = .vote i T j (.notarize (proposal G (first G N (pks.map some)))) g ∨
        c = .vote i T j (.finalize (proposal G (first G N (pks.map some)))) g) : Base G N pks ((c, r) :: log) := by
  refine ⟨b.size, ?_, b.launched.mono (List.suffix_cons _ _), fun x hx => ?_⟩
  · rw [← b.keys]
    rcases hc with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl | rfl⟩ <;> rfl
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr (.inr hc)
    · exact b.calls x hx
theorem Base.fits (b : Base G N pks log) (h1 : 1 ≤ N) (h2 : N ≤ 1024) (hf : ¬ Failed G log) :
    (first G N (pks.map some)).Fits (S G) := by
  refine ⟨?_, rfl, by rwa [size_first], by rwa [size_first], ?_, fun m hm => ?_⟩
  · by_contra hn
    exact hf (.inr (.inl ⟨_, _, b.launched, rfl, hn⟩))
  · simp only [first, List.map_map]
    refine List.Nodup.map_on (fun x hx y hy e => ?_) List.nodup_range
    rw [List.mem_range] at hx hy
    have e' : be 48 x = be 48 y := by simpa using congrArg List.Vector.toList e
    exact be_inj 48 x y (by norm_num; omega) (by norm_num; omega) e'
  · simp only [first, List.mem_map, List.mem_range] at hm
    obtain ⟨j, hj, rfl⟩ := hm
    by_contra hn
    have : j < pks.length := b.size ▸ hj
    refine hf (.inl ⟨pks[j], by rw [b.keys]; exact List.getElem_mem _, fun e => hn ?_⟩)
    simpa [reply, this] using e

theorem launch_of (k : Term → Adversary)
    (hk : ∀ pks l t, Base G N pks l → Leaves Q (From G N (k (first G N (pks.map some))) l t)) :
    Leaves Q (From G N (launch G N k) [] ([], [])) := by
  refine draws_of N _ _ _ (by simp) (by simp) fun pks l t h1 h2 h3 => ?_
  have ok : Allowed G l (.launch (first G N (pks.map some)).turn) := ⟨rfl, fun g ⟨r, hr⟩ => by simpa using h3 _ hr⟩
  refine ask_of (answer_pass ok t) fun r hr => ?_
  rw [hr]
  refine hk pks _ _ ⟨h1, by simpa [keys] using h2, ⟨_, List.mem_cons_self⟩, fun x hx => ?_⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact .inr (.inl rfl)
  · exact .inl (h3 x hx)

/-! ## The honest view -/

/-- If no key failed, the replies to a round of votes form a list that passes. -/
theorem passes_of {T : Term} {s : Subject} {lists rs} (hl : rs.length = N)
    (hm : ∀ x ∈ (votes G N T s lists).zip rs, x ∈ log) (hf : ¬ Failed G log) : Passes (S G) T s (listOf N rs) := by
  refine ⟨List.pairwise_map.2 List.pairwise_lt_range, fun x hx => ?_⟩
  simp only [listOf, List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  have hj' : j < rs.length := hl ▸ hj
  have := hm (.vote j T j s ⟨block G T, T.turn, lists⟩, rs[j]) (List.mem_iff_getElem.2
    ⟨j, by simp [votes, hj, hj'], by simp [votes]⟩)
  by_contra hn
  refine hf (.inr (.inr ⟨_, _, _, _, _, _, this, fun ⟨sig, e, hs⟩ => hn ?_⟩))
  simpa [reply, hj', e] using hs

theorem view_of (hL : 2 ≤ G.length) (hv : ∀ y x, G.valid y x) (h1 : 1 ≤ N) (h2 : N ≤ 1024) (b : Base G N pks log)
    (st : Store) :
    Leaves (fun r => Passed r.1.2 ∨ Failed G r.1.2) (From G n (view G N (first G N (pks.map some))) log st) := by
  by_cases hf : Failed G log
  · exact failed_stays _ hf st
  have hT := b.fits h1 h2 hf
  have hq : ∀ rs, quorum (first G N (pks.map some)).size ≤ (listOf N rs).length := fun rs => by
    simp [size_first, listOf, quorum]
  have he : epochOf G.length 1 = 0 := Nat.div_eq_of_lt (by omega)
  refine asks_of (J := Base G N pks) _ _ _ _ b (fun c hc l bl => ?_) fun rs l t hl bl hm => ?_
  · simp only [votes, List.mem_map, List.mem_range] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    refine ⟨⟨bl.live hj, hT, bl.holds hj, by simp, rfl, he, (by decide : (0 : U64) < 1), fun w a c => ?_, ?_, .inl ⟨⟨rfl, rfl, ?_⟩, hv _ _, ?_⟩⟩,
      fun r => bl.cons r (.inr ⟨_, _, _, _, .inl rfl⟩)⟩
    · have a : 0 < w.val := a
      have c : w.val < 1 := c
      omega
    · exact (if_pos rfl).mpr ⟨.inl rfl, he, .inr rfl⟩
    · exact fun h => absurd rfl h
    · rw [if_pos hT.1]; rfl
  by_cases hf : Failed G l
  · exact failed_stays _ hf t
  have hp := passes_of (by simpa [votes] using hl) hm hf
  refine asks_of (J := Base G N pks) _ _ _ _ bl (fun c hc l bl => ?_) fun rs' l t hl bl hm => ?_
  · simp only [votes, List.mem_map, List.mem_range] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    exact ⟨⟨bl.live hj, hT, bl.holds hj, by simpa using ⟨hp, hq rs⟩, by simp [Rule]⟩,
      fun r => bl.cons r (.inr ⟨_, _, _, _, .inr rfl⟩)⟩
  by_cases hf : Failed G l
  · exact failed_stays _ hf t
  have hp' := passes_of (by simpa [votes] using hl) hm hf
  have ok : Allowed G l (.accept (first G N (pks.map some)) (block G (first G N (pks.map some)))
      (.finalized 0 1 0 (listOf N rs'))) := by
    refine ⟨hT, .inl bl.launched, fun x hx => ?_, hq rs'⟩
    simp only [Reason.lists, List.mem_singleton] at hx
    subst hx
    exact hp'
  refine ask_of (answer_pass ok t) fun r hr => ?_
  · have b' := bl.cons r.1.1 (.inl ⟨_, _, _, rfl⟩ : (∃ T h why, Call.accept (first G N (pks.map some))
      (block G (first G N (pks.map some))) (.finalized 0 1 0 (listOf N rs')) = .accept T h why) ∨ _)
    refine .inl ⟨block G (first G N (pks.map some)), ?_, fun ⟨x, hx⟩ => ?_⟩
    · show Trusted r.1.2 _
      rw [hr]
      exact .few (.genesis b'.launched) ⟨_, _, List.mem_cons_self⟩ b'.few
    · change _ ∈ r.1.2 at hx
      rw [hr] at hx
      have e : block G (first G N (pks.map some)) = (first G N (pks.map some)).turn := by simpa using b'.calls _ hx
      exact absurd (congrArg Header.height e) (by decide : (1 : U64) ≠ 0)

/-- **The first term has few faulty members.** On every suite and in every outcome, the launch lists the N drawn keys, the
first term has few faulty members, and it fits unless the suite failed. -/
theorem launched (G : Setting) (N : ℕ) (h1 : 1 ≤ N) (h2 : N ≤ 1024) :
    ∀ log ∈ (Env.closed.law (play G N (launch G N fun _ => .ret ()))).support, ∃ T : Term, Did log (.launch T.turn) ∧
      T.size = N ∧ (∀ j < N, Holds log T j j) ∧ Few log T ∧ (T.Fits (S G) ∨ Failed G log) := by
  refine fun _ => of_support (P := fun log => ∃ T : Term, Did log (.launch T.turn) ∧ T.size = N ∧
    (∀ j < N, Holds log T j j) ∧ Few log T ∧ (T.Fits (S G) ∨ Failed G log)) (play_of (launch_of _ fun _ _ _ b => ?_))
  exact ⟨_, b.launched, size_first _, fun _ hj => b.holds hj, b.few, or_iff_not_imp_right.2 (b.fits h1 h2)⟩

theorem passed_leaves (G : Setting) (N : ℕ) (hL : 2 ≤ G.length) (hv : ∀ y x, G.valid y x) (h1 : 1 ≤ N) (h2 : N ≤ 1024) :
    Leaves (fun log => Passed log ∨ Failed G log) (play G N (launch G N (view G N))) :=
  play_of (launch_of _ fun _ _ t b => view_of hL hv h1 h2 b t)

/-- **A block beyond genesis is trusted.** On every suite, with an application that passes every block, each outcome of
one honest view has a trusted header other than genesis, unless the suite failed. -/
theorem passed (G : Setting) (N : ℕ) (hL : 2 ≤ G.length) (hv : ∀ y x, G.valid y x) (h1 : 1 ≤ N) (h2 : N ≤ 1024) :
    ∀ log ∈ (Env.closed.law (play G N (launch G N (view G N)))).support, Passed log ∨ Failed G log := fun _ hl =>
  of_support (passed_leaves G N hL hv h1 h2) hl

/-! ## On a suite that never fails -/

section
variable {α β : Type}
/-- Each result that the closed program returns with a chance above zero meets P. -/
def Sure (P : α → Prop) : Closed α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Sure P (k b)
  | .ask x _ => x.elim
theorem sure_bind {P : α → Prop} {P' : β → Prop} {p : Closed α} {f : α → Closed β} (hp : Sure P p)
    (hf : ∀ a, P a → Sure P' (f a)) : Sure P' (p.bind f) := by
  induction p with
  | ret a => exact hf a hp
  | draw p k ih => exact fun b hb => ih b (hp b hb)
  | ask x => exact x.elim
theorem sure_of {P P' P'' : α → Prop} {p : Closed α} (h : Leaves P p) (h' : Sure P' p) (e : ∀ a, P a → P' a → P'' a) :
    Sure P'' p := by
  induction p with
  | ret a => exact e a h h'
  | draw p k ih => exact fun b hb => ih b (h b) (h' b hb)
  | ask x => exact x.elim
theorem sure_of_leaves {P : α → Prop} {p : Closed α} (h : Leaves P p) : Sure P p := by
  induction p with
  | ret a => exact h
  | draw p k ih => exact fun b _ => ih b (h b)
  | ask x => exact x.elim
theorem chance_of_sure {P : α → Prop} {p : Closed α} (h : Sure P p) : chance (P <$> p) = 1 := by
  have : (ex p fun a => ind (P a)) = 1 := by
    induction p with
    | ret a => exact ind_true h
    | draw p k ih =>
      rw [ex_draw, ← p.tsum_coe]
      refine tsum_congr fun b => ?_
      by_cases hb : b ∈ p.support
      · rw [ih b (h b hb), mul_one]
      · rw [(p.apply_eq_zero_iff b).2 hb, zero_mul]
    | ask x => exact x.elim
  rw [chance_map, this]; rfl
end

/-- The store holds the keys of the log, each from the key generation, and each vote got an answer of the signer. -/
def Fine (G : Setting) (log : Log) (st : Store) : Prop :=
  st.1.map (·.1) = keys log ∧ (∀ k ∈ st.1, k ∈ G.keygen.support) ∧
    ∀ i T j s g r, (Call.vote i T j s g, r) ∈ log →
      ∃ k ∈ st.1, ∃ m, T.seats[j]? = some m ∧ k.1 = m.key ∧ r ∈ (G.sign k.2 (message (S G) T j s)).support

theorem shows_keep (l : List KeyCall) (hl : ∀ k ∈ l, ∃ a b c, k = .shown a b c) (st : Store) :
    Leaves (fun r => r.2.1 = st.1)
      ((l.forM fun k => (fun _ => ()) <$> call k : Keyed Unit).serve (store (S G) n) st) := by
  induction l generalizing st with
  | nil => rfl
  | cons k l ih =>
    obtain ⟨a, b, c, rfl⟩ := hl k (by simp)
    exact ih (fun k m => hl k (by simp [m])) (st.1, .shown a b c :: st.2)

theorem fine_step (c : Call) (log : Log) (st : Store) (h : Fine G log st) :
    Sure (fun r => Fine G r.1.2 r.2) ((answer G c log).serve (store (S G) n) st) := by
  by_cases ok : Allowed G log c
  swap
  · simp only [answer, ok, if_false, pure_eq, serve_ret]
    exact h
  simp only [answer, ok, if_true, bind_eq, pure_eq, serve_bind]
  refine sure_bind (sure_of_leaves (shows_keep _ (by cases c <;> simp [Call.shows] <;> grind) st)) ?_
  rintro ⟨_, ks, tr⟩ rfl
  obtain ⟨h1, h2, h3⟩ := h
  have keep : ∀ {c r} (tr), (∀ pk, (c, r) ≠ (Call.draw, some pk)) → (∀ i T j s g, c = .vote i T j s g →
      ∃ k ∈ st.1, ∃ m, T.seats[j]? = some m ∧ k.1 = m.key ∧ r ∈ (G.sign k.2 (message (S G) T j s)).support) →
      Fine G ((c, r) :: log) (st.1, tr) := by
    intro c r tr a b
    refine ⟨?_, h2, fun i T j s g r' m => ?_⟩
    · rw [h1]
      cases c <;> cases r <;> first | rfl | exact absurd rfl (a _)
    · rcases List.mem_cons.1 m with e | m
      · cases e; exact b _ _ _ _ _ rfl
      · exact h3 _ _ _ _ _ _ m
  cases c with
  | draw =>
    simp only [Call.act, call_eq, serve_ask, store]
    split
    · intro k hk
      refine ⟨by simp [keys_cons_draw, h1], fun x hx => ?_, fun i T j s g r m => ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · exact h2 x hx
        · rwa [List.mem_singleton.1 hx]
      · obtain ⟨k', a, b⟩ := h3 i T j s g r (by simpa using m)
        exact ⟨k', List.mem_append_left _ a, b⟩
    · exact keep _ (by simp) (by simp)
  | vote i T j s g =>
    obtain ⟨m, hm, hk⟩ := ok.2.2.1
    rw [← h1, List.getElem?_map, Option.map_eq_some_iff] at hk
    obtain ⟨k, hk, e⟩ := hk
    simp only [Call.act, call_eq, serve_ask, store, hk]
    intro r hr
    refine keep _ (by simp) fun _ _ _ _ _ e' => ?_
    cases e'
    exact ⟨k, List.mem_of_getElem? hk, m, hm, e, hr⟩
  | other i m =>
    simp only [Call.act, call_eq, serve_ask, store]
    split
    · exact fun r _ => keep _ (by simp) (by simp)
    · exact keep _ (by simp) (by simp)
  | corrupt i =>
    simp only [Call.act, call_eq, serve_ask, store]
    split <;> exact keep _ (by simp) (by simp)
  | _ => exact keep _ (by simp) (by simp)

theorem fine_run (A : Adversary) (log : Log) (st : Store) (h : Fine G log st) :
    Sure (fun r => Fine G r.1.2 r.2) (From G n A log st) := by
  induction A generalizing log st with
  | ret a => exact h
  | draw p k ih => exact fun b _ => ih b log st h
  | ask c k ih =>
    unfold From
    rw [serve_ask, serve_bind]
    exact sure_bind (fine_step c log st h) fun r hr => ih r.1.1 r.1.2 r.2 hr

theorem sure_play {P : Log → Prop} (A : Adversary) (h : ∀ log st, Fine G log st → P log) : Sure P (play G n A) := by
  unfold play run
  rw [map_eq, map_eq, serve_bind]
  exact sure_bind (P := fun r : Log × Store => P r.1)
    (sure_bind (fine_run A [] ([], []) ⟨rfl, by simp, by simp⟩) fun r hr => h _ _ hr) fun _ hr => hr

/-- On a correct suite no run fails, whatever the adversary does. -/
theorem never_failed (hC : Correct (S G)) (A : Adversary) : Sure (fun log => ¬ Failed G log) (play G n A) := by
  refine sure_play A fun log st ⟨h1, h2, h3⟩ => ?_
  rintro (⟨pk, m, hn⟩ | ⟨g, K, _, e, hn⟩ | ⟨i, T, j, s, g, r, m, hn⟩)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (h1 ▸ m)
    exact hn (hC.1 k (h2 k hk)).1
  · exact hn (fun z => hC.2 K (e ▸ z))
  · obtain ⟨k, hk, x, hm, e, hr⟩ := h3 _ _ _ _ _ _ m
    obtain ⟨sig, rfl, hv⟩ := (hC.1 k (h2 k hk)).2 _ r hr
    exact hn ⟨sig, rfl, x, hm, e ▸ hv⟩

/-- **With chance 1.** On a correct suite, one honest view gives a trusted header other than genesis. -/
theorem passed_surely (G : Setting) (N : ℕ) (hL : 2 ≤ G.length) (hv : ∀ y x, G.valid y x) (h1 : 1 ≤ N) (h2 : N ≤ 1024)
    (hC : Correct (S G)) : chance (Passed <$> play G N (launch G N (view G N))) = 1 :=
  chance_of_sure (sure_of (passed_leaves G N hL hv h1 h2) (never_failed hC _) fun _ a b => a.resolve_right b)

/-- A correct suite exists. -/
theorem correct_exists : ∃ S, Correct S :=
  ⟨⟨fun _ _ => .replicate 48 1, 1, (fun b : Fin 256 => ([b], [b])) <$> unif (Fin 256), fun sk _ => pure (some sk),
    fun pk _ sig => sig == pk⟩, fun k hk => by
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
      exact ⟨rfl, fun m r hr => ⟨[b], (PMF.mem_support_pure_iff ..).1 hr, by simp⟩⟩,
    fun _ => (by decide : (List.Vector.replicate 48 1 : Digest) ≠ zero)⟩

/-! ## On ML-DSA-65 and cSHAKE256 -/

/-- A loop of FIPS 204 passed its bound, so that a key is empty or a vote got no signature, or a committee has the
digest zero. -/
def GaveUp (G : Setting) (log : Log) : Prop :=
  [] ∈ keys log ∨ (∃ i T j s g, (Call.vote i T j s g, none) ∈ log) ∨
  ∃ (g : Header) (K : Committee), Did log (.launch g) ∧ g.next = K.digest (S G) ∧ ¬ g.IsTurn

open Fips204 in
theorem standard_key {b rnd} {k : Bytes × Bytes} (hk : k ∈ (standard b rnd).keygen.support) : k.1 = [] ∨
    k.1.length = 1952 ∧ ∀ M sig, some sig ∈ ((standard b rnd).sign k.2 (0 :: 0 :: M)).support →
      (standard b rnd).verify k.1 (0 :: 0 :: M) sig := by
  obtain ⟨xi, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
  cases e : keyGen ml65 real b (List.ofFn xi) with
  | none => exact .inl rfl
  | some k =>
    obtain ⟨pk, sk⟩ := k
    have c := Fips204.Main.correct ml65 (.inr (.inl rfl)) real b pk sk
    obtain ⟨-, A, hp⟩ := c.1 _ e
    refine .inr ⟨?_, fun M sig hs => ?_⟩
    · obtain ⟨-, -, -, -, -, rfl, -⟩ := hp
      have l : sk.length = 4032 := A
      simp only [Option.getD_some, pkEncode, List.length_append]
      rw [length_flatMap_const _ _ _ fun w => simpleBitPack_length w _, Vector.length_toList]
      simp only [skDecode, Fips204.part, List.length_take, List.length_drop, l]
      decide
    · obtain ⟨r, -, hr⟩ := (PMF.mem_support_map_iff ..).1 hs
      simp only [unformat_format, Option.bind_some, Option.getD_some, Option.join_eq_some_iff] at hr
      simp only [standard, Option.getD_some, decide_eq_true_eq]
      exact ⟨[], M, unformat_format M, (c.2 A hp M r [] [] sig).2.2.1 hr⟩

/-- **On the standards.** With ML-DSA-65 and cSHAKE256, after any test on public keys, one honest view gives a trusted header other than genesis, unless
a loop of FIPS 204 passes its bound, the digest of the first committee is zero or a drawn key fails the test. -/
theorem passed_standard (b rnd test) (G : Setting) (N : ℕ) (hS : S G = (standard b rnd).afterTest test) (hL : 2 ≤ G.length)
    (hv : ∀ y x, G.valid y x) (h1 : 1 ≤ N) (h2 : N ≤ 1024) :
    chance ((fun log => Passed log ∨ GaveUp G log ∨ ∃ pk ∈ keys log, test pk = false) <$>
      play G N (launch G N (view G N))) = 1 := by
  refine chance_of_sure (sure_of (passed_leaves G N hL hv h1 h2) (sure_play
    (P := fun log => Failed G log → GaveUp G log ∨ ∃ pk ∈ keys log, test pk = false) _
    fun log st ⟨a1, a2, a3⟩ => ?_) fun _ a b => a.imp_right b)
  obtain ⟨S0, L, v⟩ := G
  change S0 = _ at hS
  subst hS
  have empty : ∀ k ∈ st.1, k.1 = [] → [] ∈ keys log := fun k hk e => a1 ▸ List.mem_map.2 ⟨k, hk, e⟩
  rintro (⟨pk, m, hn⟩ | h | ⟨i, T, j, s, g, r, m, hn⟩)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (a1 ▸ m)
    exact .inl (.inl (empty k hk ((standard_key (rnd := rnd) (a2 k hk)).resolve_right fun h => hn h.1)))
  · exact .inl (.inr (.inr h))
  · cases r with
    | none => exact .inl (.inr (.inl ⟨_, _, _, _, _, m⟩))
    | some sig =>
      obtain ⟨k, hk, x, hm, e, hr⟩ := a3 _ _ _ _ _ _ m
      cases t : test k.1 with
      | false => exact .inr ⟨k.1, a1 ▸ List.mem_map.2 ⟨k, hk, rfl⟩, t⟩
      | true =>
        exact .inl (.inl (empty k hk ((standard_key (rnd := rnd) (a2 k hk)).resolve_right fun h =>
          hn ⟨sig, rfl, x, hm, e ▸ Bool.and_eq_true_iff.2 ⟨t, h.2 _ _ hr⟩⟩)))

end Consensus.Witness.Launch
