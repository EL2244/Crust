import OneRound.LowerBound
import OneRound.EvidenceTools

/-! The lower bound in the full game: an adversary of the game of `Model.lean` is one of the game of `Game.lean`. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

variable {X : Type} {Y : X → Type} {Server W K D : Type} {T : ℕ}

/-- A scheme read as a one-round protocol for the set `S`: the first step of the client, one reply from each server in
its first state, and the output of the second step, from a state that the first step can leave. -/
noncomputable def Scheme.oneRound (P : Scheme Y Server T W K) (S : Sets Server T) (word : D ↪ W) : Protocol Y S.1 D K where
  Pub := Unit
  State := P.Stored
  Msg := Option P.Req
  Reply := Option P.Rep
  Mem := P.Client × W × P.Coins
  Coins := P.Coins₀ × P.Coins
  setup pw r := (fun set => (set.1, (), fun k => set.2 k)) <$> P.setup (word pw) r.1
  first pw _ r := (fun step => (fun k => step.2.1 k, step.1, word pw, r.2)) <$> P.next (P.start S) (word pw) r.2 fun _ => none
  serve k st m _ := match m with
    | none => pure none
    | some req => Prod.fst <$> P.serve k st P.state P.session req
  finish mem replies :=
    if ∃ O, ((P.next (P.start S) mem.2.1 mem.2.2 fun _ => none).run O).1 = mem.1 then
      (fun step => step.2.2.join) <$> P.next mem.1 mem.2.1 mem.2.2 fun k => if h : k ∈ S.1 then replies ⟨k, h⟩ else none
    else pure none

/-- The game with a uniform oracle, at most `qU` honest recoveries and no typing errors. -/
@[reducible] noncomputable def Scheme.plainGame [Fintype X] [∀ x, Fintype (Y x)] [Fintype D] (P : Scheme Y Server T W K)
    (M : Finset Server) (qU : ℕ) (word : D ↪ W) : P.Game :=
  { D, C := Fin qU, I := Unit, Ω := Oracle Y, M, word, typed _ := word, oracle := id }

namespace Scheme.Game

variable {P : Scheme Y Server T W K} {G : P.Game} (H : G.Plain) (all : ∀ x, P.Public x)

/-- An oracle algorithm as moves. -/
def asks {α : Type} (B : Alg Y α) : Alg (Move.Seen (G := G)) α := B.sub fun x => Alg.query (Y := Move.Seen (G := G)) (.query x (all x))

theorem steer_asks {α : Type} {B : Alg Y α} {n : ℕ} (h : B.Queries n) (s : G.Run) :
    ∃ l : List X, l.length ≤ n ∧ (asks all B).steer H.step s = (B.run H.ask, { s with asked := l ++ s.asked }) := by
  induction B generalizing n s with
  | ret a => exact ⟨[], n.zero_le, rfl⟩
  | ask x next ih =>
    match n, h with
    | n + 1, h =>
      obtain ⟨l, hl, e⟩ := ih _ (h (H.ask x)) { s with asked := x :: s.asked }
      exact ⟨l ++ [x], by simpa, e.trans (by simp [Alg.run])⟩

/-- One request to the server `dst i`, if there is one. -/
def sends {ι : Type} (dst : ι → Server) (m : ι → Option P.Req) (i : ι) : Alg (Move.Seen (G := G)) (Option P.Rep) :=
  match m i with
  | none => .ret none
  | some req => Alg.query (Y := Move.Seen (G := G)) (.request (dst i) 0 req)

theorem steer_sends {ι : Type} {dst : ι → Server} (inj : Function.Injective dst) (out : ∀ i, dst i ∉ G.M)
    (m : ι → Option P.Req) {l : List ι} (hl : l.Nodup) (s : G.Run)
    (new : ∀ i ∈ l, s.state (dst i) = P.state ∧ s.session (dst i) (.inl 0) = P.session) :
    let r := (Alg.list (sends dst m) l).steer H.step s
    r.1 = (fun i _ => (m i).bind fun req => (H.serve (dst i) (.inl 0) P.state P.session req).1) ∧
      r.2.asked = s.asked ∧ r.2.tests = s.tests ∧ r.2.requests.length ≤ s.requests.length + l.length := by
  induction l generalizing s with
  | nil => exact ⟨funext fun _ => funext fun h => by simp at h, rfl, rfl, le_rfl⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    have one : ∃ s', (sends dst m a).steer H.step s =
        ((m a).bind fun req => (H.serve (dst a) (.inl 0) P.state P.session req).1, s') ∧ s'.asked = s.asked ∧
        s'.tests = s.tests ∧ s'.requests.length ≤ s.requests.length + 1 ∧
        ∀ k, k ≠ dst a → s'.state k = s.state k ∧ s'.session k = s.session k := by
      unfold sends
      cases m a with
      | none => exact ⟨s, rfl, rfl, rfl, by omega, fun _ _ => ⟨rfl, rfl⟩⟩
      | some req =>
        simp only [Alg.query, Alg.steer, H.request_go (out a), new a (by simp)]
        exact ⟨_, rfl, rfl, rfl, le_rfl, fun k hk => by simp [Run.served, hk]⟩
    obtain ⟨s', e, h₁, h₂, h₃, h₄⟩ := one
    obtain ⟨r, r₁, r₂, r₃⟩ := ih hl s' fun i hi => by
      have := h₄ (dst i) (inj.ne (by rintro rfl; exact ha hi))
      rw [this.1, this.2]
      exact new i (by simp [hi])
    simp only [Alg.list, Alg.steer_bind, e, Alg.steer, r]
    refine ⟨funext fun i => funext fun _ => ?_, r₁.trans h₁, r₂.trans h₂, by simp only [List.length_cons]; omega⟩
    split_ifs with h
    · subst h; rfl
    · rfl

end Scheme.Game

open Scheme.Game

attribute [-instance] Subtype.instDecidableEq instDecidableEqFin

variable [Fintype X] [∀ x, Fintype (Y x)] [Fintype D] {P : Scheme Y Server T W K} (all : ∀ x, P.Public x)
  {S : Sets Server T} {word : D ↪ W} {M : Finset S.1} (A : (P.oneRound S word).Adversary M) (qU : ℕ)

local notation "𝔾" => P.plainGame (M.map (Function.Embedding.subtype _)) qU word

/-- The messages of one honest client to the corrupt servers, if there is a client. -/
noncomputable def overhear : Alg (Move.Seen (G := 𝔾)) (M → Option P.Req) :=
  if h : 0 < qU then .ask (.start ⟨0, h⟩ S) fun _ => .ask (.advance ⟨0, h⟩ ()) fun seen =>
    .ret fun k => (seen.1 k).bind Sum.getLeft?
  else .ret fun _ => none

/-- The same adversary in the full game. It reads only the requests to corrupt servers and causes no refusal. -/
noncomputable def Protocol.Adversary.full : (𝔾).Adversary := fun key st =>
  (overhear qU).bind fun m =>
    (asks all (A.send key () (fun k => st ⟨k, mem_map_of_mem _ k.2⟩) m)).bind fun sent =>
      (Alg.each (sends (fun k : ↥Mᶜ => (k.1 : Server)) sent.1)).bind fun replies => asks all (A.guess sent.2 replies)

theorem Protocol.Adversary.result_full [Fintype Server] {n : ℕ} (hA : A.Queries n) (real : Bool) (ω : (𝔾).Ω × (𝔾).Draw) :
    ((result (A.full all qU) real ω).2.requests.length ≤ T - #M ∧ (result (A.full all qU) real ω).2.asked.length ≤ n) ∧
      ∀ r₀ r rc rs, (∀ h : 0 < qU, rc = ω.2.2.2.2 ⟨0, h⟩) →
      (qU = 0 → A.recoveries = 0) → ((result (A.full all qU) real ω).1 = true ↔
        A.Accepts real (ω.2.1, ω.2.2.1, ω.1, (ω.2.2.2.1, r), (r₀, rc), rs)) := by
  obtain ⟨O, pw, random, r₀, coins⟩ := ω
  obtain ⟨a, b, hab, ha, hb⟩ := hA
  let H := honest (G := 𝔾) O real (pw, random, r₀, coins)
  obtain ⟨m, s₁, e₁, asked₁, tests₁, req₁, state₁, session₁, hm⟩ : ∃ m s₁,
      (overhear (M := M) (word := word) qU).steer H.step (.init _) = (m, s₁) ∧ s₁.asked = [] ∧ s₁.tests = 0 ∧
      s₁.requests = [] ∧ s₁.state = (fun _ => P.state) ∧ s₁.session = (fun _ _ => P.session) ∧
      ∀ h : 0 < qU, m = fun k : M => ((P.next (P.start S) (word pw) (coins ⟨0, h⟩) fun _ => none).run O).2.1 k := by
    unfold overhear
    split_ifs with h
    · simp only [Alg.steer]
      rw [H.start_go rfl, H.advance_go (now := P.start S) (by simp) (by simp [Run.Waits, Run.init])]
      refine ⟨_, _, rfl, rfl, by simp [Run.moved, Run.Tests, Run.init], rfl, rfl, rfl, fun _ => funext fun k => ?_⟩
      have : (k.1 : Server) ∈ M.map (Function.Embedding.subtype _) := mem_map_of_mem _ k.2
      have none (s : (𝔾).Run) (c) (h : s.sent c = fun _ => none) : s.replies c = fun _ => none :=
        funext fun k => ite_eq_left (congrFun h k)
      rw [none _ _ rfl]
      simp only [seen, this, ite_true, H, honest]
      cases ((P.next (P.start S) (word pw) (coins ⟨0, h⟩) fun _ => Option.none).run O).2.1 k <;> rfl
    · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun h' => (h h').elim⟩
  let set := (P.setup (word pw) r₀).run O
  let sent := (A.send (if real then set.1 else random) () (fun k => set.2 k) m).run O
  obtain ⟨l₂, h₂, e₂⟩ := steer_asks H all (ha (if real then set.1 else random) () (fun k => set.2 k) m) s₁
  obtain ⟨r, asked₃, tests₃, req₃⟩ := steer_sends H (dst := fun k : ↥Mᶜ => (k.1 : Server))
    (Subtype.val_injective.comp Subtype.val_injective) (fun k => by simpa using mem_compl.1 k.2) sent.1
    (nodup_toList univ) { s₁ with asked := l₂ ++ s₁.asked } fun i _ => by simp [state₁, session₁]
  obtain ⟨l₄, h₄, e₄⟩ := steer_asks H all (hb sent.2 fun k => (sent.1 k).bind fun req =>
    ((P.serve k (set.2 k) P.state P.session req).run O).1) ((Alg.list (sends (fun k : ↥Mᶜ => (k.1 : Server)) sent.1)
      univ.toList).steer H.step { s₁ with asked := l₂ ++ s₁.asked }).2
  rw [Eq.trans (show result (A.full all qU) real (O, pw, random, r₀, coins) = _ by
    rw [result, run_play, Alg.drive_eq_steer]
    refine (Alg.steer_bind ..).trans ?_
    erw [e₁, Alg.steer_bind, e₂, Alg.steer_bind, Alg.each, Alg.steer_bind]
    simp only [Alg.steer]
    erw [r]
    rfl) e₄]
  refine ⟨⟨req₃.trans ?_, ?_⟩, fun _ _ rc rs hrc zero => ?_⟩
  · simp [req₁, card_compl, S.2]
  · simp only [asked₃]
    simp only [asked₁, List.length_append, List.length_nil]
    omega
  · have : A.send (if real then set.1 else random) () (fun k => set.2 k) m = A.send (if real then set.1 else random) ()
        (fun k => set.2 k) fun k => ((P.next (P.start S) (word pw) rc fun _ => none).run O).2.1 k := by
      by_cases h : 0 < qU
      · rw [hm h, hrc h]
      · have := zero (by omega)
        unfold Protocol.Adversary.recoveries at this
        split_ifs at this with blind
        exact blind ..
    simp only [Protocol.Adversary.Accepts, Scheme.oneRound, Alg.run_map, sent, this]
    refine Eq.congr_left (congrArg _ (congrArg _ (funext fun k => ?_)))
    have (o : Option P.Req) : (o.bind fun req => ((P.serve k (set.2 k) P.state P.session req).run O).1) =
        ((P.oneRound S word).serve k (set.2 k) o (rs k)).run O := by cases o <;> simp [Scheme.oneRound]
    exact this _

theorem Protocol.Adversary.advantage_full [Fintype Server] [Fintype K] {n : ℕ} (hA : A.Queries n)
    (zero : qU = 0 → A.recoveries = 0) : Scheme.Game.advantage (A.full all qU) = A.advantage := by
  have side (real) : Pr (fun ω => (result (A.full all qU) real ω).1 = true) = Pr (A.Accepts real) := by
    let Q := P.oneRound S word
    -- Both games read one outcome: that of the small game with coins for all clients.
    rw [← Pr_marginal (C := Fin qU → P.Coins) (.refl _) (A.Accepts real)]
    by_cases h : 0 < qU
    · rw [← Pr_marginal (A := (D × K × Q.World) × (Fin qU → P.Coins)) (C := P.Coins × P.Coins × P.Coins₀ × (S.1 → Q.Coins))
        ⟨fun ((pw, κ, O, (r₀, r), (r₀', rc), rs), coins) =>
          ((O, pw, κ, r₀, Function.update coins ⟨0, h⟩ rc), coins ⟨0, h⟩, r, r₀', rs),
        fun ((O, pw, κ, r₀, coins), c, r, r₀', rs) =>
          ((pw, κ, O, (r₀, r), (r₀', coins ⟨0, h⟩), rs), Function.update coins ⟨0, h⟩ c), fun ((_, _, _, (_, _), (_, _), _), _) => by simp, fun _ => by simp⟩]
      exact congrArg Pr (funext fun ((pw, κ, O, (r₀, r), (r₀', rc), rs), coins) =>
        propext ((A.result_full all qU hA real _).2 r₀' r rc rs (fun _ => by simp) zero))
    · rw [← Pr_marginal (A := (D × K × Q.World) × (Fin qU → P.Coins)) (C := P.Coins × Q.Coins × (S.1 → Q.Coins))
        ⟨fun ((pw, κ, O, (r₀, r), rc, rs), coins) => ((O, pw, κ, r₀, coins), r, rc, rs),
        fun ((O, pw, κ, r₀, coins), r, rc, rs) => ((pw, κ, O, (r₀, r), rc, rs), coins), fun _ => rfl, fun _ => rfl⟩]
      exact congrArg Pr (funext fun ((pw, κ, O, (r₀, r), (r₀', rc), rs), coins) =>
        propext ((A.result_full all qU hA real _).2 r₀' r rc rs (fun h' => (h h').elim) zero))
  exact congr(|$((Pr_inst ..).trans ((side true).trans (Pr_inst ..))) - $((Pr_inst ..).trans ((side false).trans (Pr_inst ..)))|)

/-- Theorem 3 in the full game: if recovery takes one round and `f₀ < T ≤ 2 f₀`, an adversary that corrupts servers of `S`,
sends at most one request for each honest server of `S` and has `qU ≤ 1` honest clients beats `1 / |D|`, and
`(qU + 1) / |D|` if there are three passwords. -/
theorem lower_bound_full [∀ x, Nonempty (Y x)] [Fintype Server] [Fintype K] [Nonempty K] (P : Scheme Y Server T W K)
    (all : ∀ x, P.Public x) (S : Sets Server T) (word : D ↪ W) {q f₀ : ℕ} {π : ℝ} (hq : (P.oneRound S word).Queries q)
    (q1 : 1 ≤ q) (low : f₀ < T) (high : T ≤ 2 * f₀) (hD : 2 ≤ Fintype.card D)
    (hπ : ∀ pw, π ≤ Pr ((P.oneRound S word).Recovers pw)) :
    ∃ M : Finset S.1, #M ≤ f₀ ∧ ∃ (A : (P.oneRound S word).Adversary M) (qU : ℕ), qU ≤ 1 ∧
      (∀ real ω, (result (A.full all qU) real ω).2.requests.length ≤ T - #M ∧
        (result (A.full all qU) real ω).2.asked.length ≤ 2 ^ 28 * q ^ 3) ∧
      ((if 3 ≤ Fintype.card D then qU else 0) + 1 + 1 / 32) / Fintype.card D - (1 - π) - 2 / Fintype.card K ≤
        advantage (A.full all qU) := by
  have card : Fintype.card S.1 = T := by simp [S.2]
  obtain ⟨M, hM, A, hA, adv⟩ : ∃ M : Finset S.1, #M ≤ f₀ ∧ ∃ A : (P.oneRound S word).Adversary M,
      A.Queries (2 ^ 28 * q ^ 3) ∧ ((if 3 ≤ Fintype.card D then A.recoveries else 0) + 1 + 1 / 32) / Fintype.card D -
        (1 - π) - 2 / Fintype.card K ≤ A.advantage := by
    split_ifs with h
    · exact lower_bound_recoveries _ hq q1 (low.trans_eq card.symm) (card.trans_le high) h hπ
    · simpa only [Nat.cast_zero, zero_add] using lower_bound _ hq q1 (low.trans_eq card.symm) (card.trans_le high) hD hπ
  exact ⟨M, hM, A, A.recoveries, A.recoveries_le_one, fun real ω => (A.result_full all _ hA real ω).1,
    adv.trans_eq (A.advantage_full all _ hA id).symm⟩

end OneRound
