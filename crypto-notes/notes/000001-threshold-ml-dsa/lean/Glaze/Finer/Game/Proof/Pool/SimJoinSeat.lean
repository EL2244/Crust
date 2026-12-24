import Glaze.Finer.Game.Proof.Pool.SimFrameSeat
-- A copy of `Glaze.Game.Proof.Pool.SimJoinSeat` for cells of 11 bits and more signers.
/-! # The relation after a member takes its coins -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ} {t : Right Γ} {i : Party Γ.ρ} {id : B32}

/-- The coins once `i` has taken its shares. -/
def took (c : Coins Γ) (i : Party Γ.ρ) (u : ℕ → Party Γ.ρ → Coin) : Coins Γ := { c with taken := insert i c.taken, shares := some u }
def firstSeat (c : Coins Γ) (known : ℕ → Coin) : Seat Γ := { set := c.set, size := c.blocks * Γ.ρ.K, coins := 0, known }
def Up.seated (u : Up Γ) (i : Party Γ.ρ) (id : B32) (c : Coins Γ) (known : ℕ → Coin) : Up Γ :=
  { u.sit i id (firstSeat c known) with joins := (id, c.blocks) :: u.joins }
def Left.seated (s : Left Γ) (w : Log (scheme₂ Γ)) (i : Party Γ.ρ) (id : B32) (c : Coins Γ) (u : ℕ → Party Γ.ρ → Coin) (key : KeySt Γ)
    (known : ℕ → Coin) : Left Γ :=
  ((w, s.1.2), s.hash, s.up.seated i id c known, { s.coin with coins := update s.coin.coins id (some (took c i u)) }, key, s.sec, s.toss)
def Stand.seated (g : Stand Γ) (i : Party Γ.ρ) (id : B32) (c : Coins Γ) (table hidden : Tab (Ora₂.Ans (Γ := Γ)))
    (coins : ℕ → Coin) : Stand Γ :=
  { g with table, hidden, ideal := { g.ideal with coins := update g.ideal.coins id (some c) },
           held := update g.held (id, i) fun n => (coins n).1 }
def Right.seated (t : Right Γ) (w : Log (scheme₂ Γ)) (w₁ : Log (scheme Γ)) (i : Party Γ.ρ) (id : B32) (c : Coins Γ)
    (u : ℕ → Party Γ.ρ → Coin) (table hidden : Tab (Ora₂.Ans (Γ := Γ))) (coins : ℕ → Coin) (q : Pool Γ) : Right Γ :=
  ((w, update t.st i ((t.st i).1, update (t.st i).2 id (some { set := c.set, size := c.blocks * Γ.ρ.K, coins })),
    Stand.seated t.stand i id (took c i u) table hidden coins),
    ⟨w₁, t.cfg.state, update t.cfg.shared id (some { q with joined := insert i q.joined })⟩, t.table)

theorem Rel.seated (R : Rel C k s t) {c : Coins Γ} (hi : i ∉ C) (hc : s.coin.coins id = some c) (mem : i ∈ c.set) (new : i ∉ c.taken)
    {u : ℕ → Party Γ.ρ → Coin} (old : ∀ v ∈ c.shares, u = v) (named : ∀ n < c.blocks * Γ.ρ.K, ∀ l, l ≠ c.last → u n l = c.named n l)
    {key : KeySt Γ} (hK : key.K = s.key.K) (ho : key.ora = s.key.ora) (grow : ∀ z v, s.key.hidden z = some v → key.hidden z = some v)
    (read : ∀ n < c.blocks * Γ.ρ.K, ∀ l ∈ (c.set \ C).erase i, key.hidden (.pads 0 id (min i l) (max i l) n) ≠ none)
    {known : ℕ → Coin} (k₁ : ∀ n, c.blocks * Γ.ρ.K ≤ n → known n = 0) (k₂ : c.set ∩ C = ∅ → known = 0) {coins : ℕ → Coin}
    (hcoins : ∀ n, coins n = if n < c.blocks * Γ.ρ.K then u n i + known n +
      signed (c.set \ C) i fun l => (key.hidden (.pads 0 id (min i l) (max i l) n)).getD (0 : Coin) else 0)
    {w w₁} (logs : Logs C k w w₁ (s.up.seated i id c known)) {q : Pool Γ}
    (hq : (t.cfg.shared id).or (some { set := c.set, blocks := c.blocks }) = some q) :
    Rel C k (s.seated w i id c u key known) (t.seated w w₁ i id c u (joined (key, s.sec, s.toss)) key.hidden coins q) := by
  have S := R.seats
  have free : s.up.seats i id = none := by
    by_contra e
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨-, -, -, a, ha, -, -, b, -⟩ := S.honest i id p hp
    obtain rfl : c = a := Option.some.inj (hc.symm.trans ha)
    exact new b
  have nl : s.up.lists id = none := S.no_list hc mem hi fun p hp => by rw [free] at hp; cases hp
  set s' := s.seated w i id c u key known with hs'
  set t' := t.seated w w₁ i id c u (joined (key, s.sec, s.toss)) key.hidden coins q with ht'
  have here : s'.coin.coins id = some (took c i u) := update_self ..
  have there {id'} (e : id' ≠ id) : s'.coin.coins id' = s.coin.coins id' := update_of_ne e ..
  have cases {l id' p} (h : s'.up.seats l id' = some p) := sit_cases (u := s.up) h
  have self : s'.up.seats i id = some (firstSeat c known) := sit_self ..
  have other {l id'} (h : l = i → id' ≠ id) : s'.up.seats l id' = s.up.seats l id' := sit_other h
  have keep {l id' p} (h : s.up.seats l id' = some p) : s'.up.seats l id' = some p :=
    (other fun a b => by rw [a, b, free] at h; cases h).trans h
  have back {l id'} {P : Seat Γ → Prop} (h : ¬ P (firstSeat c known)) : (∃ p ∈ s'.up.seats l id', P p) ↔ ∃ p ∈ s.up.seats l id', P p :=
    ⟨fun ⟨p, hp, a⟩ => by
      obtain ⟨-, -, rfl⟩ | ⟨-, e⟩ := cases hp
      exacts [absurd a h, ⟨p, e, a⟩], fun ⟨p, hp, a⟩ => ⟨p, keep hp, a⟩⟩
  have agree {id'} (e : id' ≠ id) : Up.Agree id' s.up s'.up := ⟨fun l => other fun _ => e, rfl, fun _ _ => rfl⟩
  have fixed {l id' p} (h : s.up.seats l id' = some p) :
      coinOf C s'.coin s'.key.hidden l id' p = coinOf C s.coin s.key.hidden l id' p := S.coin_fixed h (fun a ha sh => by
    by_cases e : id' = id
    · subst e
      obtain rfl : c = a := Option.some.inj (hc.symm.trans ha)
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 sh
      rw [here, hv, ← old v hv]; rfl
    · rw [there e, Option.mem_def.1 ha]; rfl) grow
  have mine : coinOf C s'.coin s'.key.hidden i id (firstSeat c known) = coins := by
    funext n; rw [hcoins, coinOf, here]; rfl
  have pair : s'.key.pair = s.key.pair := by funext a b; exact congrFun₂ hK _ _
  have shift {id'} (n x) (h : t.Shift C id' n x) : t'.Shift C id' n x := by
    by_cases e : id' = id
    · exact absurd h (R.no_shift (e ▸ nl) n x)
    · rwa [shift_congr (t := t) (t' := t') (update_of_ne e ..) (update_of_ne e ..)
        (fun l => update_of_ne (by simp [e]) ..) rfl fun _ _ => rfl]
  refine ⟨rfl, logs, ?_, ?_, ?_, ?_, R.good⟩
  · have T := R.tables
    exact ⟨T.hash, fun z => (T.ora z).trans (congrFun ho z).symm, rfl, rfl, T.tossed, T.lists,
      congrArg (update · id _) T.coins, T.bound, T.proved, T.empty, T.tr⟩
  · refine ⟨fun l id' p h => ?_, fun id' a ha => ?_, fun l id' p h => ?_, fun a id' l => ?_, fun id' l x h => ?_, S.rooted, fun id' l => ?_,
      fun l id' p h => ?_, S.sound, fun id' => ?_, S.tossed, fun l id' p h seven => ?_, S.drawn, fun l hl id' h hh => ?_,
      fun l id' p h => ?_, S.vault⟩
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := cases h
      · exact ⟨hi, mem, by simp [firstSeat], _, here, rfl, rfl, mem_insert_self .., by simp [took], read⟩
      · obtain ⟨a₁, a₂, a₃, a, ha, b₁, b₂, b₃, b₄, b₅⟩ := S.honest l id' p h
        have g n hn m hm : s'.key.hidden _ ≠ none := fun e => by
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (b₅ n hn m hm)
          cases (grow _ _ hv).symm.trans e
        by_cases e : id' = id
        · subst e
          obtain rfl : c = a := Option.some.inj (hc.symm.trans ha)
          exact ⟨a₁, a₂, a₃, _, here, b₁, b₂, mem_insert_of_mem b₃, by simp [took], g⟩
        · exact ⟨a₁, a₂, a₃, a, (there e).trans ha, b₁, b₂, b₃, b₄, g⟩
    · have seat {l id'} (h : s.up.seats l id' ≠ none) : s'.up.seats l id' ≠ none := by
        obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 h
        simp [keep hp]
      by_cases e : id' = id
      · subst e
        obtain rfl : took c i u = a := Option.some.inj (here.symm.trans ha)
        obtain ⟨a₁, a₂, a₃, a₄, -⟩ := S.taken id' c hc
        refine ⟨a₁, a₂, a₃, fun l hl b => ?_, fun v hv => ?_⟩
        · rcases mem_insert.1 hl with rfl | hl
          exacts [by simp [self], seat (a₄ l hl b)]
        · cases hv; exact named
      · obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := S.taken id' a ((there e).symm.trans ha)
        exact ⟨a₁, a₂, a₃, fun l hl b => seat (a₄ l hl b), a₅⟩
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := cases h
      exacts [⟨rfl, rfl, rfl, rfl, k₁, k₂⟩, S.blank l id' p h]
    · have low : ¬ (if a = 2 then 5 else 1) ≤ (firstSeat c known).step := by split_ifs <;> simp [firstSeat]
      refine ⟨(S.names a id' l).1.trans (back low).symm, fun p hp b => ?_⟩
      obtain ⟨-, -, rfl⟩ | ⟨-, h⟩ := cases hp
      exacts [absurd b low, (S.names a id' l).2 p h b]
    · exact ⟨(S.seen id' l x h).1, (back (by simp [firstSeat])).2 (S.seen id' l x h).2⟩
    · refine ⟨fun x hx => (back (by simp [firstSeat])).2 ((S.lam id' l).1 x hx), fun p hp b => ?_⟩
      obtain ⟨-, -, rfl⟩ | ⟨-, h⟩ := cases hp
      · simp [firstSeat] at b
      · rw [fixed h]; exact (S.lam id' l).2 p h b
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := cases h
      exacts [by simp [firstSeat], S.roots l id' p h]
    · refine ⟨(S.lists id').1, fun L hL => ?_⟩
      have e : id' ≠ id := fun e => by subst e; cases nl.symm.trans hL
      simp only [there e, (agree e).seats, (agree e).due, (agree e).leaf]
      exact (S.lists id').2 L hL
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := cases h
      · simp [firstSeat] at seven
      · have e : id' ≠ id := fun e => S.not_ready (e ▸ nl) h seven
        simp only [there e, (agree e).sound]
        exact S.ready l id' p h seven
    · obtain ⟨p, hp, a⟩ := S.ledger l hl id' h hh
      exact ⟨p, keep hp, a⟩
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := cases h
      · refine iff_of_false (by simp [firstSeat]) fun e => ?_
        obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 e
        obtain ⟨p, hp, -⟩ := S.ledger l hi id' h hh
        cases free.symm.trans hp
      · exact S.entered l id' p h
  · have A := R.parties
    have round {l id' p} (h : s.up.seats l id' = some p) : roundOf C s' l id' p = roundOf C s l id' p := by
      simp only [roundOf, fixed h]; rfl
    have rounds {l id'} (h : l = i → id' ≠ id) :
        (s'.up.seats l id').map (roundOf C s' l id') = (s.up.seats l id').map (roundOf C s l id') := by
      rw [other h]
      rcases e : s.up.seats l id' with _ | p
      exacts [rfl, congrArg some (round e)]
    refine ⟨fun l hl => ?_, fun l id' p hp => ?_, fun l hl => pair ▸ A.key l hl, A.approved,
      fun l hl id' => A.pools_mono (t' := t') hl shift⟩
    · rw [pair]
      by_cases e : l = i
      · subst e
        refine (update_self ..).trans ?_
        rw [A.stand l hl]
        refine congrArg _ (funext fun id' => ?_)
        by_cases e : id' = id
        · subst e
          have n (a : Fin 3) : s.sec.names (a, id', l) = none := by_contra fun e => by
            obtain ⟨p, hp, -⟩ := (S.names a id' l).1.1 e
            cases free.symm.trans hp
          rw [update_self, self, Option.map_some, roundOf, mine]
          show _ = some (Round.mk _ _ _ _ _ ((s.sec.names _).getD 0) ((s.sec.names _).getD 0) ((s.sec.names _).getD 0) _ _ _ _ _ _ _)
          rw [n, n, n]; rfl
        · rw [update_of_ne e, rounds fun _ => e]
      · refine (update_of_ne e ..).trans ((A.stand l hl).trans (congrArg _ (funext fun id' => (rounds fun a => absurd a e).symm)))
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨e, h⟩ := cases hp
      · rw [mine]; exact update_self ..
      · rw [fixed h]
        exact (update_of_ne (fun a => by cases a; exact e rfl rfl) ..).trans (A.held l id' p h)
  · have A := R.pools
    have qhere : t'.cfg.shared id = some { q with joined := insert i q.joined } := update_self ..
    have qthere {id'} (e : id' ≠ id) : t'.cfg.shared id' = t.cfg.shared id' := update_of_ne e ..
    refine ⟨fun id' => ?_, fun id' q' hq' => ?_⟩
    · by_cases e : id' = id
      · subst e
        exact iff_of_false (by simp [qhere]) fun a => by cases (a i).symm.trans self
      · simp only [qthere e, (agree e).seats]; exact A.absent id'
    · by_cases e : id' = id
      · subst e
        obtain rfl := Option.some.inj (qhere.symm.trans hq')
        have nl' : s'.up.lists id' = none := nl
        have base : q.set = c.set ∧ q.blocks = c.blocks ∧ q.tag = none ∧ (∀ l, l ∈ q.joined ↔ s.up.seats l id' ≠ none) ∧
            (∀ l, q.entries l = if l ∈ C then none else (s.up.seats l id').bind fun p => if 1 ≤ p.step then some p.entries else none) ∧
            (∀ n, q.twists n = none) ∧ ∀ n, q.shares n = none := by
          rcases e : t.cfg.shared id' with _ | q₀ <;> rw [e] at hq <;> cases hq
          · simp [(A.absent id').1 e]
          · obtain ⟨a, ha, a₁, a₂, a₃, a₄, a₅, a₆, a₇, -⟩ := A.present id' q e
            obtain rfl : c = a := Option.some.inj (hc.symm.trans ha)
            simp only [nl, S.no_tag nl, S.no_real nl, S.no_twists nl] at a₃ a₄ a₅ a₆ a₇
            exact ⟨a₁, a₂, a₃, by simpa using a₄, by simpa using a₅, a₆, a₇⟩
        obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := base
        refine ⟨_, here, a₁, a₂, a₃.trans (S.no_tag nl).symm, fun l => ?_, fun l => ?_, fun n => (a₆ n).trans (S.no_twists nl n).symm,
          fun n => (a₇ n).trans (congrArg (Option.map _) (S.no_real nl n)).symm, fun l hl p hp one z hz => ?_⟩
        · by_cases e : l = i
          · simp [e, self]
          · simp [nl', e, a₄, other fun a => absurd a e]
        · by_cases e : l = i
          · subst e; simp [a₅, hi, free, self, firstSeat]
          · simp [nl', a₅, other fun a => absurd a e]
        · obtain ⟨-, -, rfl⟩ | ⟨-, h⟩ := cases hp
          · simp [firstSeat] at one
          · obtain ⟨q₀, h₀⟩ := Option.ne_none_iff_exists'.1 fun e => by cases ((A.absent id').1 e l).symm.trans h
            obtain ⟨-, -, -, -, -, -, -, -, -, a⟩ := A.present id' q₀ h₀
            exact absurd (a l hl p h one z hz).1 (S.not_ready nl h)
      · obtain ⟨a, ha, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := A.present id' q' ((qthere e).symm.trans hq')
        refine ⟨a, (there e).trans ha, a₁, a₂, a₃, ?_, ?_, a₆, ?_, fun l hl p hp one z hz => ?_⟩
        · simp only [(agree e).seats]; exact a₄
        · simp only [(agree e).seats, (agree e).leaf]; exact a₅
        · simp only [(agree e).moved]; exact a₇
        · obtain ⟨b₁, b₂, x, b₃, b₄⟩ := a₈ l hl p (((agree e).seats l).symm.trans hp) one z hz
          exact ⟨b₁, b₂, x, shift _ _ b₃, b₄⟩

end Glaze.Game.Hybrid
