import RimeCapped.Witness.Any.Gather
import RimeCapped.Witness.AlgebraCombine
/-! # The honest run: all compute one input, tags pass and masks cancel -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
variable {G : Sharing} {D : Draws G} {O : Ora D} {key : Key G} {P : Plan G} {W W' : World G} {msg : Bytes} {ω : ℕ} {gid : Dig} {S : Signers G}

/-- The coordinator's test, and what it then gives out. -/
def given (O : Ora D) (ω : ℕ) (k : PK) (msg : Bytes) (w : Vec 6 (ZMod 16)) (z : Vec 5 ℤ) : Option Forgery :=
  let mu := O.mu k msg; let σ := combine k (O.ct mu w) (O.ch mu w) w z
  if size z < 524288 - 196 ∧ (∀ p, useHint (σ.h p) (reached k (O.ch mu w) z p) = w p) ∧ weight σ.h ≤ ω then some (msg, σ) else none
theorem given_eq {k w z σ} : given O ω k msg w z = some σ ↔ (size z < 524288 - 196 ∧
    (∀ p, useHint ((combine k (O.ct (O.mu k msg) w) (O.ch (O.mu k msg) w) w z).h p) (reached k (O.ch (O.mu k msg) w) z p) = w p) ∧
    weight (combine k (O.ct (O.mu k msg) w) (O.ch (O.mu k msg) w) w z).h ≤ ω) ∧ (msg, combine k (O.ct (O.mu k msg) w) (O.ch (O.mu k msg) w) w z) = σ := by
  simp only [given, Option.ite_none_right_eq_some, Option.some.injEq]
theorem ct_ne (mu w) : O.ct mu w ≠ [] := fun h => by have := congrArg List.length h; rw [Ora.ct, length_take48] at this; cases this
theorem given_ne {k w z σ} (h : given O ω k msg w z = some σ) : σ ≠ nothing :=
  (given_eq.1 h).2 ▸ fun h => ct_ne _ _ (congrArg (·.2.ct) h)
/-- A session is gather, followed by Combine on public values. -/
theorem session_split {o} (c : Crewed O key P (session D P ω msg).run W o W') : ∃ g, Crewed O key P (gather D P msg flaggedByAll).run W g W' ∧
    o = g.bind fun x => (O.aimed P x.1 x.2.1).bind fun e =>
      given O ω (.of P.a P.t) msg e.2 (G.ρ.offset e.1 + fun p => ((∑ n, x.2.2 n) p).valMinAbs) := by
  rcases c.obind with ⟨c₀, rfl⟩ | ⟨⟨r, j, z⟩, T, c₁, c₂⟩
  · exact ⟨none, c₀, rfl⟩
  rcases (c₂.read (Reads.aimed P r j)).nbind with ⟨h, rfl, rfl⟩ | ⟨⟨e, w⟩, h, c₃⟩
  · exact ⟨_, c₁, by rw [Option.bind_some, h]; rfl⟩
  replace c := Crewed.read ((Reads.digest _ _).bind (.challengeOf _ _)) c₃
  have last {p : Prop} {v : Forgery} (c : Crewed O key P (test p >>= fun _ => pure v : OptionT (Crew D) _).run T o W') :
      (∀ d, o = @ite _ p d (some v) none) ∧ W' = T := by
    rcases c.nbind with ⟨h, e, e'⟩ | ⟨_, h, c⟩
    · exact ⟨fun _ => e.trans (if_neg (by simpa using h)).symm, e'⟩
    · exact ⟨fun _ => c.pure.1.trans (if_pos (by simpa using h)).symm, c.pure.2⟩
  obtain ⟨e₁, rfl⟩ := last c
  exact ⟨_, c₁, by rw [Option.bind_some, h, Option.bind_some]; dsimp only [given] at e₁ ⊢; exact e₁ _⟩
theorem last_empty (B : Begun O P) (mu n) : B.last mu ∅ n = O.C (.view3 (O.C (.view2 B.vw B.sd B.es)) mu B.live) := by
  rw [Begun.last, Begun.told, if_neg (notMem_empty _)]
/-- The masks cancel in the sum of all responses. -/
theorem responses_sum (B : Begun O P) (mu j e I r) : ∑ n, B.response key mu j n (B.set mu j e I r n) =
    ∑ n, plain key (P.S.at n) P.S (B.set mu j e I r n).1 := by
  let c := O.ch mu (B.w j e I r)
  let x : Dig := O.C (.mask (O.C (.view3 (O.C (.view2 B.vw B.sd B.es)) mu B.live)) j (O.ct mu (B.w j e I r)) c)
  have l n : B.response key mu j n (B.set mu j e I r n) =
      plain key (P.S.at n) P.S (B.set mu j e I r n).1 + (O.side P n).masks (P.S.at n) P.S x := by
    simp only [x, c, Begun.response, Begun.label, Begun.set]
    rw [last_empty]
  simp only [l, sum_add_distrib, masks_sum, add_zero]
theorem plain_sum (hT : 1 ≤ G.ρ.T) (B : Begun O P) (mu j e I r) : ∑ n, plain key (P.S.at n) P.S (B.set mu j e I r n).1 =
    fun p => Int.cast ((∑ n, (B.Y n j).1 + scale (O.ch mu (B.w j e I r)) (total key).1) p) := by
  rw [← responses_total hT key P.S, ← cast_sum]
  refine sum_congr rfl fun _ _ => ?_
  unfold plain
  simp only [Begun.set, Begun.y]
theorem honest_ends {v} (e : Ends O (answer D) (honest D ω gid S msg) v) : let P := v.plan gid S 0
    ∃ o s, v.out = o.getD nothing ∧ Crewed O v.key P (session D P ω msg).run P.fresh o (v.state, s) := by
  obtain ⟨m, c⟩ := e
  rw [honest, serve_map] at c
  obtain ⟨u, c, e⟩ := can_map.1 c
  obtain ⟨e, e'⟩ := Prod.mk.inj e
  have := (Ends.run (v := ⟨v.a, v.key, v.checks, u.1, u.2⟩) ⟨m, c⟩).2
  exact ⟨u.1.1, u.1.2, e, e' ▸ this⟩
/-- What the coordinator gives out is accepted at the input of w. -/
theorem is_verified {v : View G Forgery} {t w z} (k : v.state.key = some t) (g : given O ω (.of v.a t) msg w z = some v.out) (new) :
    weight v.out.2.h ≤ ω ∧ v.out.1 = msg ∧ Is O.rel (Verified D new v) (new v (O.mu (.of v.a t) msg ++ w1Encode w)) := by
  obtain ⟨⟨a, b, c⟩, e⟩ := given_eq.1 g
  obtain ⟨p, p', -⟩ := combine_passes (Q := Empty) (R := fun _ => Unit) O.H (.of v.a t) msg w z b a
  refine ⟨e ▸ c, e ▸ rfl, ?_⟩
  rw [Verified, k, Option.elim]
  refine (is_forged O _ _ _).congr ?_
  have p : w1At (.of v.a t) v.out.2 (O.H v.out.2.ct) = w := e ▸ p
  have p' : size (centred v.out.2.z) < 524288 - 196 := e ▸ p'
  rw [p, show v.out.1 = msg from e ▸ rfl]
  exact propext ⟨And.right, fun h => ⟨⟨p', e ▸ rfl⟩, h⟩⟩
theorem not_verified {v : View G Forgery} (e : v.out = nothing) (new) : ¬ Can O.rel (Verified D new v) True := fun c => by
  rw [Verified] at c
  rcases k : v.state.key with _ | t <;> rw [k, Option.elim] at c
  · exact (can_pure.1 c).mp trivial
  · have := (of_eq_true ((is_forged O _ _ _).eq _ c).symm).1.2
    rw [e] at this
    exact ct_ne _ _ this.symm
/-- After all have responded, msg alone is approved, the input is released, and each honest signer gave one response. -/
theorem released (hT : 1 ≤ G.ρ.T) {B : Begun O P} {j e I r} (fl : Flagged key B msg P.fresh W')
    (A : Answered key B msg j (B.set (muOf O P msg) j e I r) P.fresh W') :
    (msg ∈ W'.1.approved ∧ ∀ m ∈ W'.1.approved, m = msg) ∧ Released W'.1.flags (muOf O P msg ++ w1Encode (B.w j e I r)) ∧
      ∀ i ∈ P.S.honest, (W'.1.books i).res = 1 := by
  have ne := honest_nonempty hT P.S
  let vw := O.C (.view3 (O.C (.view2 B.vw B.sd B.es)) (muOf O P msg) B.live)
  have mem i (hi : i ∈ P.S.honest) : (i, P.S, vw, j, muOf O P msg ++ w1Encode (B.w j e I r)) ∈ W'.1.flags := by
    obtain ⟨n, rfl, h⟩ := exists_at_honest hi
    refine (fl.frame.flags _).2 (.inr ⟨n, h, mem_flagsOf.2 ⟨j, _, A.ready n, ?_⟩⟩)
    rw [show vw = B.last _ ∅ n from (last_empty B _ n).symm]; rfl
  refine ⟨⟨(fl.frame.approved _).2 (.inr ⟨rfl, ne⟩), fun m hm => ((fl.frame.approved m).1 hm).elim nofun (·.1)⟩,
    ⟨_, mem _ ne.choose_spec, rfl, mem⟩, fun i hi => ?_⟩
  obtain ⟨n, rfl, h⟩ := exists_at_honest hi
  have := (A.has n).books
  rw [World.side, if_neg h, books_fresh] at this
  rw [this]; rfl
/-- A run gives nothing, or a signature at a released input. -/
theorem signed_or (hT : 1 ≤ G.ρ.T) {v} (e : Ends O (answer D) (honest D ω gid S msg) v) : v.out = nothing ∨ ∃ input,
    (weight v.out.2.h ≤ ω ∧ v.out.1 = msg ∧ (msg ∈ v.state.approved ∧ ∀ m ∈ v.state.approved, m = msg) ∧ Released v.state.flags input ∧
      ∀ i ∈ S.honest, (v.state.books i).res = 1) ∧ ∀ new, Is O.rel (Verified D new v) (new v input) := by
  obtain ⟨o, s, e₁, c⟩ := honest_ends e
  obtain ⟨g, c₁, e₂⟩ := session_split c
  rcases o with _ | σ
  · exact .inl e₁
  rcases gather_ends (start_fresh rfl rfl) c₁ with ⟨rfl, -⟩ | ⟨B, fl, ⟨rfl, -⟩ | ⟨j, -, rd, A, rfl⟩⟩
  iterate 2 cases e₂
  obtain ⟨x, I, r, L, rfl, -⟩ := A.lives hT
  rw [Option.bind_some, L.aimed, Option.bind_some, ← show v.out = σ from e₁] at e₂
  have h new := is_verified fl.frame.key e₂.symm new
  exact .inr ⟨_, ⟨(h fun _ _ => True).1, (h fun _ _ => True).2.1, released hT fl A⟩, fun new => (h new).2.2⟩

theorem agrees : Agrees := fun G hT D ω gid S msg pick => by
  refine ⟨odds_zero fun O _ v e c => ?_, odds_zero fun O _ v e c => ?_, odds_zero fun O _ v e c => ?_, odds_zero fun O _ v e c => ?_,
    fun w => tied G D w _ ▸ odds_zero fun O _ v e c => ?_⟩
  · obtain ⟨n, n', i, i', u, u', ready, ready', j, r, hr, r', hr', s, s', ne⟩ := of_eq_true (can_pure.1 c).symm
    rcases gather_ends e.run.1 e.run.2 with ⟨-, st⟩ | ⟨B, fl, -⟩
    · exact st.unflagged _ _ _ _ s
    cases fl.held _ _ _ _ s; cases fl.held _ _ _ _ s'
    obtain ⟨-, x, I, y, L⟩ := Begun.lives_of_ready hr
    rw [(L.eq_set hr).1, (L.eq_set hr').1] at ne
    exact ne (Prod.ext ((last_empty B _ n).trans (last_empty B _ n').symm) rfl)
  · obtain ⟨x, hx, n, hn⟩ := of_eq_true (can_pure.1 c).symm
    obtain ⟨st, c⟩ := e.run
    rw [show v.out.1 = some x from hx] at c
    rcases c.obind with ⟨-, h⟩ | ⟨r, T, c₁, c'⟩
    · cases h
    rcases reveals_ends st c₁ with ⟨h, -⟩ | ⟨B, h, sh⟩ <;> cases h
    obtain ⟨_, c₂, ⟨⟩⟩ := c'.olift
    rw [(signs_ends (skip := ∅) rfl sh.has (fun n _ => B.tagged _ n) c₂).1] at hn
    cases (if_neg (notMem_empty _)).symm.trans hn
  · obtain ⟨x, hx, n⟩ := of_eq_true (can_pure.1 c).symm
    obtain ⟨st, c⟩ := e.run
    rw [show v.out.1 = some x from hx] at c
    rcases gather_ends st c with ⟨h, -⟩ | ⟨B, -, ⟨h, -⟩ | ⟨j, -, rd, A, h⟩⟩ <;> cases h
    obtain ⟨x, I, r, -, rfl, -⟩ := A.lives hT
    exact n ⟨_, A.clear, responses_sum B ..⟩
  · obtain ⟨b, c, h⟩ := can_bind.1 c
    obtain ⟨n, h⟩ := of_eq_true (can_pure.1 h).symm
    obtain ⟨_, p, k⟩ := (signed_or hT e).resolve_left n
    exact h ((k _).eq _ c ▸ p)
  · rcases signed_or hT e with n | ⟨_, p, k⟩
    · exact not_verified n _ c
    have := (of_eq_true ((k _).eq _ c).symm).2
    split_ifs at this
    · exact this (p.2.1 ▸ p.2.2.1.1)
    · exact this p.2.2.2.1
end RimeCapped.Any.Wit
