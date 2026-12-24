import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinHelped.Witness.Bytes.CtlGateMsgStart
import MoulinHelped.Witness.OnBytes.RunBytesLap
noncomputable section
namespace MoulinHelped.ByteMove.Run.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Approvals (pubs hashOf Does keyOf)

variable {tab : Wit.Tab kit} {h : Bytes → Dig} {pk : Sit → Bytes} {S : Script} {L : Low Below S.g h}

abbrev gbT (S : Script) : Task Tri := .batch univ S.key 4
abbrev gbName (S : Script) (h : Bytes → Dig) (pk : Sit → Bytes) : Bytes := dgOf tK S.ν S.B h (keyTask (yOf h pk)) 31
abbrev gbParts (S : Script) (h : Bytes → Dig) (pk : Sit → Bytes) : List Bytes :=
  batchTask (yOf h pk) (gbName S h pk) (Approvals.keyOf S.g h S.key.rho S.key.t)

variable (tab L pk) in
structure GbPost (n : ℕ) (w : Wires Tri) (m : Below) : Prop where
  got : Got tab pk w m
  set : Set' h pk w
  len : w.links.length = 3 + n
  same : ∀ x ∈ w.stored, x.2.1 = gbName S h pk ∧ x.2.2.1 = S.key
  rc : ∀ j, ∃ keys, (j, gbName S h pk, S.key, keys) ∈ w.stored
  runs : (L.core m).1.runs.length = 3 + n
  keyruns : ∀ c a, (L.core m).1.runs[c]? = some a → c < 3 → a.transcript.task = tK
  recs : ∀ j, (j, S.key, S.v j) ∈ (L.core m).2.stored

theorem gb_post_zero {ct : Sit → Sit → Bytes} {w m} (r : Round S ct tab L pk 31 ∅ w m) : GbPost tab pk L 0 w m := by
  obtain ⟨a, se, len, ⟨⟨A, ⟨b, -, p⟩, -⟩, -⟩, same, rc⟩ := r
  exact ⟨a, se, len, same, fun j => rc j rfl, b.2.2.1, fun c x hx _ => b.2.2.2.1 x (List.mem_of_getElem? hx), fun j => (p j).2 rfl⟩

theorem gb_briefs (sd : Sound tab L) : Walk.GbBriefs L := by
  intro s x key y u r s' a
  have v := sd _ _ _ _ a
  change (r, s') ∈ (fixed tab (.ask (.inr (.inl (.g (label (if key then "key" else "seed")) (encode (s.2.1.names.getD x [] :: y)))))
    fun u => .ret (u.read 0 192, s))).support at v
  have e := congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 v)
  simp only at e
  rw [e]
  simp [Stream.read]

theorem gb_start_step (sd : Sound tab L) (ky : Keys pk) (home : S.key.committee = 0) {n : ℕ} (hn : n < 3) {w m}
    (P : GbPost tab pk L n w m) :
    ∃ y l m', Wit.Answers kit tab ((w, m.1), m.2) (.start ⟨n, hn⟩ (encode (gbParts S h pk))) (some y)
        (({ w with links := w.links ++ [l] }, m'.1), m'.2) ∧ GbPost tab pk L (n + 1) { w with links := w.links ++ [l] } m' ∧
      (L.core m').1 = (L.core m).1.begun Task.plan ⟨n, hn⟩ (gbT S) ∧ (L.core m').2 = (L.core m).2 ∧ L.Keeps 0 m m' ∧
      l.party = ⟨n, hn⟩ ∧ l.task = gbT S ∧ l.parts = gbParts S h pk ∧ l.runBelow = .inl (3 + n) ∧ l.first = 3 + n ∧ l.n = 0 ∧ l.attempts = 0 ∧
      l.start = 0 ∧ l.last = {} ∧ l.isOpen ∧ l.nonce.length = 64 ∧
      l.seeds.length = (if (⟨n, hn⟩ : Sit) ∈ (gbT S).rounders then 2 * (gbT S).attempts else 0) ∧ ((∀ x ∈ l.seeds, L.named m' x) ∧ l.fast = false) ∧
      y.take 64 = l.nonce ∧ y.length = 64 + (if (⟨n, hn⟩ : Sit) ∈ (gbT S).rounders then 192 * l.seeds.length else 0) := by
  obtain ⟨a, ⟨e0, ro⟩, len, same, rc, runs, keyruns, recs⟩ := P
  subst e0
  let j : Sit := ⟨n, hn⟩
  let t : Task Tri := gbT S
  have ok : t.Ok := ⟨by show univ ⊆ Tri.members S.key.committee; rw [home, on_zero], ⟨j, mem_univ _⟩,
    ⟨by show Tri.minBatch S.key.committee ≤ #(univ : Finset Sit); rw [home]; exact (card_fin 3).ge, by rw [home]; rfl, by decide⟩,
    le_rfl, by decide, dvd_rfl, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun x : Sit × Bytes × KeyInfo × (Sit → ℕ) => decide (x.1 = j))).2
    (let ⟨_, mx⟩ := rc j; ⟨_, mx, decide_eq_true rfl⟩))
  have x1 : x.1 = j := by simpa using List.find?_some hx
  obtain ⟨x2, x3⟩ := same x (List.mem_of_find?_eq_some hx)
  have d : Does S.g (.start j t) (L.core m) (.sent {}) ((L.core m).1.begun Task.plan j t, (L.core m).2) :=
    does_start ⟨ok, by simp [t, Task.parties, show Tri.corrupt = ∅ from rfl], by rw [runs]; show 3 + n < 64; omega, by
      simp only [State.share, t, Task.parties, mem_univ, if_true, Option.isSome_map, List.find?_isSome]
      exact ⟨_, recs j, by simp⟩, fun u => by
      have j0 : n = 0 := leads_zero (t := t) rfl u
      subst j0
      rw [List.countP_eq_zero.2 fun a hm => by
        obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hm
        have lt : c < 3 := by
          have h1 := (List.getElem?_eq_some_iff.1 hc).1
          have h2 : c < 3 + 0 := lt_of_lt_of_eq h1 runs
          omega
        simp [keyruns c a hc lt, Task.cap, t]]
      exact Nat.one_pos⟩
  obtain ⟨y, w', m₁, p, ⟨l, e₁, c₁, kp, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, -, -, r14, r15⟩, ⟨l', el, yb1, yb2⟩⟩ :=
    Walk.gb_starts (gb_briefs sd) (name := gbName S h w.pk) (key := S.key) (keys := x.2.2.2) ro (List.length_ofFn) home
      (by rw [hx, ← x1, ← x2, ← x3]) same d
  subst e₁
  obtain rfl : l = l' := by simpa using el
  have t₁ : L.Makes (.start j (encode (gbParts S h w.pk))) (w, m) (some y) ({ w with links := w.links ++ [l] }, m₁) := p
  refine ⟨y, l, m₁, answers sd trivial t₁, ⟨a.step sd t₁, ⟨rfl, ro⟩, by simp [len]; omega, same, rc, ?_, ?_, by rw [c₁]; exact recs⟩,
    by rw [c₁], by rw [c₁], kp, r1, r2, r3, by rw [r4, runs], by rw [r5, runs], r6, r7, r8, r9, r10, r11, r14, r15, yb1, yb2⟩
  · rw [c₁]; simp [World.begun, runs]; omega
  · intro c a' e hc
    rw [c₁] at e
    simp only [World.begun] at e
    rw [List.getElem?_append_left (by rw [runs]; omega)] at e
    exact keyruns c a' e hc
end MoulinHelped.ByteMove.Run.OnBytes
