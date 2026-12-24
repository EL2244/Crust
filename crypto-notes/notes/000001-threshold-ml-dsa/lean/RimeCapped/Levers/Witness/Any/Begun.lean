import RimeCapped.Levers.Witness.Any.Rounds
import RimeCapped.Witness.Any.Begun
import RimeCapped.Levers.Proof.BasicsGrid
/-! # The values of a session that all signers have committed -/
noncomputable section
namespace RimeCapped.Levers.Any.Wit
open Classical Finset Function Common Levers.Row RimeCapped.Wit
open RimeCapped.Any (nearest Tag Masked)
variable {G : Sharing} {D : Draws G} {O : Ora D} {key : Key G} {P : Plan G}

variable (O P) in
/-- The tokens, nonces and pads of all signers. -/
structure Begun where
  (tk : Fin G.ρ.T → Dig) (Y : Fin G.ρ.T → Fin G.ρ.K → Pair) (p : Fin G.ρ.T → LowPads G.ρ) (p' : Fin G.ρ.T → HighPads G.ρ)
  hY : ∀ n j, D.nonce P.a.2 (O.C (.draw (tk n) 0 j)) = some (Y n j)
  hp : ∀ n, (O.C (.low P.gid (P.S.at n) (O.C (.seeds (tk n))).1)).2 = some (p n)
  hp' : ∀ n, (O.C (.high P.gid (P.S.at n) (O.C (.seeds (tk n))).2)).2 = some (p' n)
namespace Begun
variable (B : Begun O P) (f : ℕ) (mu : Bytes) (n : Fin G.ρ.T)
def sd : Seed := (O.C (.seeds (B.tk n))).1
def sd' : Seed := (O.C (.seeds (B.tk n))).2
def list : Dig × Dig := ((O.C (.low P.gid (P.S.at n) (B.sd n))).1, (O.C (.high P.gid (P.S.at n) (B.sd' n))).1)
def sent (j : Fin G.ρ.K) : G.ρ.Index := index (image P.a.2 (B.Y n j)) + pad (B.p n j) (B.p' n j).1
def sums : Fin G.ρ.K → G.ρ.Index := ∑ n, B.sent n
def committed : Committed G.ρ := ⟨B.tk n, B.sd n, B.sd' n, (B.list n).1, (B.list n).2, fun j => (B.p' n j).2, B.Y n⟩
def vw : Dig := O.C (.view P.gid (O.C (.file P.gid P.file)) P.S B.list B.sums)
/-- f is the number of the first slot. -/
def opened : Opened G := ⟨B.committed n, f, P.S, B.list, B.sums, B.vw, (P.a, P.t), P.file⟩
def lo (j : Fin G.ρ.K) : G.ρ.Low := low (B.sums j) - ∑ n, B.p n j
def sets (j : Fin G.ρ.K) : Fin G.ρ.J → Option (Vec 6 Fq × G.ρ.Places) := offer (G.ρ.offsets (P.a, P.t) P.file) (B.lo j) (O.C (.order B.vw B.sd j))
def es (j : Fin G.ρ.K) : Option (Fin G.ρ.J) := if h : ∃ e, (B.sets j e).isSome then some h.choose else none
def kept (j : Fin G.ρ.K) : Option (G.ρ.Fine × Kept G.ρ) := O.kept P.a.2 (B.opened 0 n) B.sd B.es B.p j
def live (j : Fin G.ρ.K) : Option G.ρ.Fine := (every fun n => (B.kept n j).map (·.1)).map fun v : Fin G.ρ.T → G.ρ.Fine => ∑ n, v n
def refined : Refined G := ⟨{ B.opened f n with vw := O.C (.view2 B.vw B.sd B.es) }, B.p, fun j => (B.kept n j).map (·.2)⟩
/-- The last view. -/
def last : Dig := O.C (.view3 (O.C (.view2 B.vw B.sd B.es)) mu B.live)
def revealed : Revealed G := ⟨{ B.refined f n with vw := B.last mu }, mu, B.live⟩
def tags : Party G → Tag := (O.side P n).sent (P.S.at n) P.S (B.last mu)
def asked : Asked G := ⟨B.list, B.sums, B.sd, B.sd', B.es, B.live, B.tags mu⟩
def ready (key : Key G) : Fin G.ρ.K → Option (Ready G.ρ × Bytes) := O.ready (P.S.at n) key (B.revealed 0 mu n) B.p' B.sd'
theorem lows : O.lows P.gid P.S B.list B.sd = some B.p := every_eq_some.2 (funext fun l => by rw [if_pos (by rfl)]; exact B.hp l)
theorem highs : O.highs P.gid P.S B.list B.sd' = some B.p' := every_eq_some.2 (funext fun l => by rw [if_pos (by rfl)]; exact B.hp' l)
theorem low_pads : (every fun n => (O.C (.low P.gid (P.S.at n) (B.sd n))).2) = some B.p := every_eq_some.2 (funext B.hp)
theorem high_pads : (every fun n => (O.C (.high P.gid (P.S.at n) (B.sd' n))).2) = some B.p' := every_eq_some.2 (funext B.hp')
theorem placed (sds' es live tags j) : O.placed P ⟨B.list, B.sums, B.sd, sds', es, live, tags⟩ j = some (B.lo j, O.C (.order B.vw B.sd j)) := by
  rw [Ora.placed, B.low_pads]; rfl
theorem index_sum (j) : B.sums j - ∑ n, pad (B.p n j) (B.p' n j).1 = ∑ n, index (image P.a.2 (B.Y n j)) := by
  simp only [sums, Finset.sum_apply, sent, sum_add_distrib, add_sub_cancel_right]
theorem low_sum (j) : B.lo j = ∑ n, low (index (image P.a.2 (B.Y n j))) := by
  simp only [lo, sums, Finset.sum_apply, sent, Row.low_sum, low_add, low_pad, sum_add_distrib, add_sub_cancel_right]
theorem kept_eq {n j v} : B.kept n j = some v ↔ ∃ e s r, B.es j = some e ∧ B.sets j e = some s ∧
    D.finer P.a.2 (B.Y n j) s.2 (O.C (.draw (B.tk n) 1 j)) = some r ∧ v = (steps s.2 r + (B.p' n j).2, ⟨s.1, s.2, (B.Y n j).1, (B.Y n j).2 + r⟩) := by
  simp only [kept, Ora.kept, Option.bind_eq_some_iff, Option.some.injEq, eq_comm (b := v)]
  exact ⟨fun ⟨e, a, I, b, r, c⟩ => ⟨e, I, r, a, b, c⟩, fun ⟨e, I, r, a, b, c⟩ => ⟨e, a, I, b, r, c⟩⟩
/-- The attempt j was kept by all, on the index e with the image and set s, and with the refinements r. -/
def Lives (j : Fin G.ρ.K) (e : Fin G.ρ.J) (s : Vec 6 Fq × G.ρ.Places) (r : Fin G.ρ.T → Vec 6 ℤ) : Prop :=
  B.es j = some e ∧ B.sets j e = some s ∧ ∀ n, D.finer P.a.2 (B.Y n j) s.2 (O.C (.draw (B.tk n) 1 j)) = some (r n)
variable (j : Fin G.ρ.K) (e : Fin G.ρ.J) (s : Vec 6 Fq × G.ρ.Places) (r : Fin G.ρ.T → Vec 6 ℤ) (k : Fin G.ρ.G)
/-- The vector a and the pick that all compute, the candidate k, the refined nonce of a signer, and what it keeps of a flagged attempt. -/
def pos : Vec 6 ℤ := position s.1 s.2 (∑ n, index (image P.a.2 (B.Y n j))) (∑ n, steps s.2 (r n))
def choice : Option (Fin G.ρ.G) :=
  pick (O.chs mu s.2 (B.pos j s r)) (G.ρ.rate (P.a, P.t) s.2 (B.pos j s r) (O.chs mu s.2 (B.pos j s r))) (O.C (.rank (B.last mu) B.sd' j))
def w : Top := candidate s.2 (B.pos j s r) k
def y (n : Fin G.ρ.T) : Pair := ((B.Y n j).1, (B.Y n j).2 + r n)
def set (n : Fin G.ρ.T) : Ready G.ρ × Bytes := (⟨s.2, B.y j r n, mu ++ w1Encode (B.w j s r k), O.ch mu (B.w j s r k) - G.ρ.fixed⟩, O.ct mu (B.w j s r k))
variable {B j e s r k n mu}
theorem Lives.kept (h : B.Lives j e s r) (n) : B.kept n j = some (steps s.2 (r n) + (B.p' n j).2, ⟨s.1, s.2, B.y j r n⟩) :=
  B.kept_eq.2 ⟨e, s, r n, h.1, h.2.1, h.2.2 n, rfl⟩
theorem Lives.live (h : B.Lives j e s r) : B.live j = some (∑ n, (steps s.2 (r n) + (B.p' n j).2)) := by
  rw [Begun.live, every_eq_some.2 (funext fun l => by rw [h.kept l]; rfl)]; rfl
theorem Lives.ready (h : B.Lives j e s r) : B.ready mu n key j = (B.choice mu j s r).bind fun k => let c := O.ch mu (B.w j s r k) - G.ρ.fixed
    if G.ρ.admits s.2 c ∧ D.accept (theta s.2 c (key.rest (P.S.at n) P.S) (B.y j r n)) (O.C (.draw (B.tk n) 2 j)) then some (B.set mu j s r k n)
    else none := by
  simp only [Begun.ready, Ora.ready, revealed, refined, h.live, h.kept, Option.map_some, Option.bind_some, opened, B.index_sum,
    sum_add_distrib, add_sub_cancel_right, committed]
  exact congrArg (Option.bind _) (funext fun n => ite_bind _)
theorem Lives.aimed (h : B.Lives j e s r) : O.aimed P (B.asked mu) mu j =
    (B.choice mu j s r).bind fun k => some (G.ρ.off (P.a, P.t) P.file e (beta (B.lo j)), B.w j s r k) := by
  simp only [Ora.aimed, asked, B.placed, h.1, show offer (G.ρ.offsets (P.a, P.t) P.file) (B.lo j) (O.C (.order B.vw B.sd j)) e = some s from h.2.1, h.live,
    Option.bind_some, B.low_pads, B.high_pads, B.index_sum, sum_add_distrib, add_sub_cancel_right]
  rfl
theorem lives_of_ready {v} (h : B.ready mu n key j = some v) : ∃ e s r, B.Lives j e s r := by
  obtain ⟨S', h, -⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u, h, -⟩ := Option.map_eq_some_iff.1 (show B.live j = some S' from h)
  have k (l) : ∃ v, B.kept l j = some v := (Option.map_eq_some_iff.1 (congrFun (every_eq_some.1 h) l)).imp fun _ h => h.1
  obtain ⟨e, I, -, a, b, -⟩ := B.kept_eq.1 (k n).choose_spec
  have f (l) : ∃ r, D.finer P.a.2 (B.Y l j) I.2 (O.C (.draw (B.tk l) 1 j)) = some r := by
    obtain ⟨e', I', r, a', b', c, -⟩ := B.kept_eq.1 (k l).choose_spec
    cases a.symm.trans a'; cases b.symm.trans b'; exact ⟨r, c⟩
  exact ⟨e, I, fun l => (f l).choose, a, b, fun l => (f l).choose_spec⟩
/-- A flagged attempt holds the values that all compute. -/
theorem Lives.eq_set (h : B.Lives j e s r) {v} (c : B.ready mu n key j = some v) : ∃ k, B.choice mu j s r = some k ∧ v = B.set mu j s r k n := by
  rw [h.ready] at c
  obtain ⟨k, a, c⟩ := Option.bind_eq_some_iff.1 c
  exact ⟨k, a, (Option.some.inj (Option.ite_none_right_eq_some.1 c).2).symm⟩
theorem lives (B : Begun O P) {j} (h : ∃ e, (B.sets j e).isSome)
    (f : ∀ n I, (D.finer P.a.2 (B.Y n j) I (O.C (.draw (B.tk n) 1 j))).isSome) : ∃ e s r, B.Lives j e s r :=
  ⟨h.choose, _, fun l => (D.finer ..).get (f l _), dif_pos h, (Option.some_get h.choose_spec).symm, fun l => (Option.some_get (f l _)).symm⟩
/-- The tags that come to the signer at the place n are those that it expects. -/
def Tagged (B : Begun O P) (mu : Bytes) (n : Fin G.ρ.T) : Prop := ∀ l ∈ P.S.honest.erase (P.S.at n),
  ∑ m with P.S.at m = l, B.tags mu m (P.S.at n) = (O.side P n).tagOf (B.last mu) l (P.S.at n)
theorem tagged (B : Begun O P) (mu n) : B.Tagged mu n := fun l hl => by
  obtain ⟨ne, hl⟩ := mem_erase.1 hl
  obtain ⟨m, rfl, hm⟩ := exists_at_honest hl
  rw [sum_eq_single_of_mem m (by simp) fun m' h ne' => absurd (at_injective _ (mem_filter.1 h).2) ne']
  by_cases h : P.S.at n ∈ G.C.1
  · simp only [tags, Ora.side, Ora.sent, if_pos h, if_neg hm]
    exact if_neg fun c => mem_honest.1 (mem_erase.1 c).2 h
  · simp only [tags, Ora.side, Ora.sent, if_neg h, if_neg hm]
    exact if_pos (mem_erase.2 ⟨ne.symm, mem_honest.2 h⟩)
end Begun
theorem begun_of {tk : Fin G.ρ.T → Dig} {c : Fin G.ρ.T → Dig × Dig × (Fin G.ρ.K → G.ρ.Index)}
    (h : ∀ n, (O.commit (P.S.at n) P.a.2 P.gid (tk n)).map (·.1) = some (c n)) : ∃ B : Begun O P,
      (∀ n, O.commit (P.S.at n) P.a.2 P.gid (tk n) = some (c n, B.committed n)) ∧ c = fun n => ((B.list n).1, (B.list n).2, B.sent n) := by
  simp only [Ora.commit, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq] at h
  choose _ h e using h
  choose Y hY p hp p' hp' e' using h
  obtain rfl : c = _ := funext fun l => (e l).symm.trans (congrArg (·.1) (e' l).symm)
  refine ⟨⟨tk, Y, p, p', fun l => congrFun (every_eq_some.1 (hY l)), hp, hp'⟩, fun l => ?_, rfl⟩
  simp only [Ora.commit, hY, hp, hp', Option.bind_some]; rfl
/-- Commit passes if no nonce fails and no stream runs out. -/
theorem commit_ne (F : O.Fits) (s : D.short = pure false ∧ D.short' = pure false) {A} (h : ∀ tk j, (D.nonce A (O.C (.draw tk 0 j))).isSome)
    (i gid tk) : O.commit i A gid tk ≠ none := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (isSome_every.2 (h tk))
  have f := F (.low gid i (O.C (.seeds tk)).1)
  have f' := F (.high gid i (O.C (.seeds tk)).2)
  rw [Cell.law, s.1] at f
  rw [Cell.law, s.2] at f'
  obtain ⟨p, e'⟩ := Apart.padded_some f
  obtain ⟨p', e''⟩ := Apart.padded_some f'
  simp [Ora.commit, e, e', e'']
/-- The masks of all signers cancel. -/
theorem masks_sum (label : Dig) : ∑ n, (O.side P n).masks (P.S.at n) P.S label = 0 := by
  rw [← masks_cancel P.S.honest fun i l => O.mask i l label, ← sum_filter_add_sum_filter_not univ fun n => P.S.at n ∈ G.C.1,
    sum_eq_zero fun n h => by simp [Ora.side, (mem_filter.1 h).2, Ora.masks, Ora.crew], zero_add]
  exact sum_bij (fun n _ => P.S.at n) (fun n h => mem_honest.2 (mem_filter.1 h).2) (fun _ _ _ _ e => at_injective _ e)
    (fun _ h => (exists_at_honest h).imp fun _ e => ⟨mem_filter.2 ⟨mem_univ _, e.2⟩, e.1⟩) fun n h => by rw [Ora.side, if_neg (mem_filter.1 h).2]; rfl
end RimeCapped.Levers.Any.Wit
