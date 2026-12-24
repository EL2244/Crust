import RimeCapped.Witness.Any.Rounds
import RimeCapped.Witness.Apart
import RimeCapped.Witness.HonestRun
/-! # The values of a session that all signers have committed -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row RimeCapped.Wit
variable {G : Sharing} {D : Draws G} {O : Ora D} {key : Key G} {P : Plan G}

variable (O P) in
/-- The tokens, nonces and pads of all signers. -/
structure Begun where
  (tk : Fin G.ρ.T → Dig) (Y : Fin G.ρ.T → Fin G.ρ.K → Pair) (p : Fin G.ρ.T → LowPads G.ρ) (p' : Fin G.ρ.T → HighPads G.ρ)
  hY : ∀ n j, D.nonce P.a.2 (O.C (.draw (tk n) 0 j)) = some (Y n j)
  hp : ∀ n, (O.C (.low P.gid (P.S.at n) (O.C (.seeds (tk n))).1)).2 = some (p n)
  hp' : ∀ n, (O.C (.high P.gid (P.S.at n) (O.C (.seeds (tk n))).2)).2 = some (p' n)
namespace Begun
variable (B : Begun O P) (f : ℕ) (mu : Bytes) (mute : Finset (Party G)) (n : Fin G.ρ.T)
def sd : Seed := (O.C (.seeds (B.tk n))).1
def sd' : Seed := (O.C (.seeds (B.tk n))).2
def list : Dig × Dig := ((O.C (.low P.gid (P.S.at n) (B.sd n))).1, (O.C (.high P.gid (P.S.at n) (B.sd' n))).1)
def sent (j : Fin G.ρ.K) : G.ρ.Index := index (image P.a.2 (B.Y n j)) + pad (B.p n j) (B.p' n j).1
def sums : Fin G.ρ.K → G.ρ.Index := ∑ n, B.sent n
def committed : Committed G.ρ := ⟨B.tk n, B.sd n, B.sd' n, (B.list n).1, (B.list n).2, fun j => (B.p' n j).2, B.Y n⟩
def vw : Dig := O.C (.view P.gid P.S B.list B.sums)
/-- f is the number of the first slot. -/
def opened : Opened G := ⟨B.committed n, f, P.S, B.list, B.sums, B.vw⟩
def sets (j : Fin G.ρ.K) : Fin G.ρ.J → Option (Places G.ρ.m) := places P.a.2 (low (B.sums j) - ∑ n, B.p n j) (O.C (.order B.vw B.sd j))
def es (j : Fin G.ρ.K) : Option (Fin G.ρ.J) := if h : ∃ e, (B.sets j e).isSome then some h.choose else none
def kept (j : Fin G.ρ.K) : Option (G.ρ.Fine × Kept G.ρ) := O.kept P.a.2 (B.opened 0 n) B.sd B.es B.p j
def live (j : Fin G.ρ.K) : Option G.ρ.Fine := (every fun n => (B.kept n j).map (·.1)).map fun v : Fin G.ρ.T → G.ρ.Fine => ∑ n, v n
def refined : Refined G := ⟨{ B.opened f n with vw := O.C (.view2 B.vw B.sd B.es) }, B.p, fun j => (B.kept n j).map (·.2)⟩
/-- The live attempts that the signer at the place n is told, and its last view. -/
def told : Fin G.ρ.K → Option G.ρ.Fine := if P.S.at n ∈ mute then fun _ => none else B.live
def last : Dig := O.C (.view3 (O.C (.view2 B.vw B.sd B.es)) mu (B.told mute n))
def revealed : Revealed G := ⟨{ B.refined f n with vw := B.last mu mute n }, mu, B.told mute n⟩
def tags : Party G → Tag := (O.side P n).sent (P.S.at n) P.S (B.last mu mute n)
def asked : Asked G := ⟨B.list, B.sums, B.sd, B.sd', B.es, B.live, B.tags mu mute⟩
def ready (key : Key G) : Fin G.ρ.K → Option (Ready G.ρ × Bytes) := O.ready (P.S.at n) P.a.2 key (B.revealed 0 mu mute n) B.p'
theorem lows : O.lows P.gid P.S B.list B.sd = some B.p := every_eq_some.2 (funext fun l => by rw [if_pos (by rfl)]; exact B.hp l)
theorem highs : O.highs P.gid P.S B.list B.sd' = some B.p' := every_eq_some.2 (funext fun l => by rw [if_pos (by rfl)]; exact B.hp' l)
theorem low_pads : (every fun n => (O.C (.low P.gid (P.S.at n) (B.sd n))).2) = some B.p := every_eq_some.2 (funext B.hp)
theorem high_pads : (every fun n => (O.C (.high P.gid (P.S.at n) (B.sd' n))).2) = some B.p' := every_eq_some.2 (funext B.hp')
theorem placed (sds' es live tags j) : O.placed P ⟨B.list, B.sums, B.sd, sds', es, live, tags⟩ j = some (B.sets j) := by
  rw [Ora.placed, B.low_pads]; rfl
theorem index_sum (j) : B.sums j - ∑ n, pad (B.p n j) (B.p' n j).1 = ∑ n, index (image P.a.2 (B.Y n j)) := by
  simp only [sums, Finset.sum_apply, sent, sum_add_distrib, add_sub_cancel_right]
theorem low_sum (j) : low (B.sums j) - ∑ n, B.p n j = ∑ n, low (index (image P.a.2 (B.Y n j))) := by
  simp only [sums, Finset.sum_apply, sent, Row.low_sum, low_add, low_pad, sum_add_distrib, add_sub_cancel_right]
theorem kept_eq {n j v} : B.kept n j = some v ↔ ∃ e I r, B.es j = some e ∧ B.sets j e = some I ∧
    D.finer P.a.2 (B.Y n j) I (O.C (.draw (B.tk n) 1 j)) = some r ∧ v = (steps I r + (B.p' n j).2, ⟨e, I, (B.Y n j).1, (B.Y n j).2 + r⟩) := by
  simp only [kept, Ora.kept, Option.bind_eq_some_iff, Option.some.injEq, eq_comm (b := v)]
  exact ⟨fun ⟨e, a, I, b, r, c⟩ => ⟨e, I, r, a, b, c⟩, fun ⟨e, I, r, a, b, c⟩ => ⟨e, a, I, b, r, c⟩⟩
/-- The attempt j was kept by all, on the offset e and the set I, with the refinements r. -/
def Lives (j : Fin G.ρ.K) (e : Fin G.ρ.J) (I : Places G.ρ.m) (r : Fin G.ρ.T → Vec 6 ℤ) : Prop :=
  B.es j = some e ∧ B.sets j e = some I ∧ ∀ n, D.finer P.a.2 (B.Y n j) I (O.C (.draw (B.tk n) 1 j)) = some (r n)
variable (j : Fin G.ρ.K) (e : Fin G.ρ.J) (I : Places G.ρ.m) (r : Fin G.ρ.T → Vec 6 ℤ)
/-- The high bits that all compute, the refined nonce of a signer, and what it keeps of a flagged attempt. -/
def w : Vec 6 (ZMod 16) := Row.highs P.a.2 e I (∑ n, index (image P.a.2 (B.Y n j))) (∑ n, steps I (r n))
def y (n : Fin G.ρ.T) : Pair := ((B.Y n j).1, (B.Y n j).2 + r n)
def set (n : Fin G.ρ.T) : Ready G.ρ × Bytes := (⟨I, B.y j r n, mu ++ w1Encode (B.w j e I r), O.ch mu (B.w j e I r)⟩, O.ct mu (B.w j e I r))
variable {B j e I r n mu mute}
theorem Lives.kept (h : B.Lives j e I r) (n) : B.kept n j = some (steps I (r n) + (B.p' n j).2, ⟨e, I, B.y j r n⟩) :=
  B.kept_eq.2 ⟨e, I, r n, h.1, h.2.1, h.2.2 n, rfl⟩
theorem Lives.live (h : B.Lives j e I r) : B.live j = some (∑ n, (steps I (r n) + (B.p' n j).2)) := by
  rw [Begun.live, every_eq_some.2 (funext fun l => by rw [h.kept l]; rfl)]; rfl
theorem Lives.ready (h : B.Lives j e I r) (hn : P.S.at n ∉ mute) : B.ready mu mute n key j = let c := O.ch mu (B.w j e I r)
    if G.ρ.admits I c ∧ D.accept (theta I c (key.rest (P.S.at n) P.S) (B.y j r n)) (O.C (.draw (B.tk n) 2 j)) then some (B.set mu j e I r n)
    else none := by
  simp only [Begun.ready, Ora.ready, revealed, refined, told, if_neg hn, h.live, h.kept, Option.map_some, Option.bind_some, opened, B.index_sum,
    sum_add_distrib, add_sub_cancel_right, w, committed, set]
  exact ite_bind _
theorem Lives.aimed (h : B.Lives j e I r) : O.aimed P (B.asked mu mute) j = some (e, B.w j e I r) := by
  simp only [Ora.aimed, asked, B.placed, h.1, h.2.1, h.live, Option.bind_some, B.low_pads, B.high_pads,
    B.index_sum, sum_add_distrib, add_sub_cancel_right, w]
theorem lives_of_ready {v} (h : B.ready mu mute n key j = some v) : P.S.at n ∉ mute ∧ ∃ e I r, B.Lives j e I r := by
  obtain ⟨S', h, -⟩ := Option.bind_eq_some_iff.1 h
  have hn : P.S.at n ∉ mute := fun c => by simp [revealed, told, c] at h
  obtain ⟨u, h, -⟩ := Option.map_eq_some_iff.1 (show B.live j = some S' by simpa only [revealed, told, if_neg hn] using h)
  have k (l) : ∃ v, B.kept l j = some v := (Option.map_eq_some_iff.1 (congrFun (every_eq_some.1 h) l)).imp fun _ h => h.1
  obtain ⟨e, I, -, a, b, -⟩ := B.kept_eq.1 (k n).choose_spec
  have f (l) : ∃ r, D.finer P.a.2 (B.Y l j) I (O.C (.draw (B.tk l) 1 j)) = some r := by
    obtain ⟨e', I', r, a', b', c, -⟩ := B.kept_eq.1 (k l).choose_spec
    cases a.symm.trans a'; cases b.symm.trans b'; exact ⟨r, c⟩
  exact ⟨hn, e, I, fun l => (f l).choose, a, b, fun l => (f l).choose_spec⟩
/-- A flagged attempt holds the values that all compute. -/
theorem Lives.eq_set (h : B.Lives j e I r) {v} (k : B.ready mu mute n key j = some v) :
    v = B.set mu j e I r n ∧ G.ρ.admits I (O.ch mu (B.w j e I r)) := by
  rw [h.ready (lives_of_ready k).1, Option.ite_none_right_eq_some] at k
  exact ⟨(Option.some.inj k.2).symm, k.1.1⟩
theorem lives (B : Begun O P) {j} (h : ∃ e, (B.sets j e).isSome)
    (f : ∀ n I, (D.finer P.a.2 (B.Y n j) I (O.C (.draw (B.tk n) 1 j))).isSome) : ∃ e I r, B.Lives j e I r :=
  ⟨h.choose, _, fun l => (D.finer ..).get (f l _), dif_pos h, (Option.some_get h.choose_spec).symm, fun l => (Option.some_get (f l _)).symm⟩
/-- If nothing can fail, each attempt lives, and each signer that is told so flags it. -/
theorem steady (B : Begun O P) {k} (St : Steady D k) (j) :
    ∃ e I r, B.Lives j e I r ∧ ∀ mu mute n key, P.S.at n ∉ mute → B.ready mu mute n key j = some (B.set mu j e I r n) := by
  obtain ⟨e, I, r, L⟩ := B.lives (j := j) ⟨⟨0, St.room.2.2.1⟩, St.tests.2.2.2 ..⟩ fun _ _ => St.draws.2.1 ..
  exact ⟨e, I, r, L, fun mu mute n key h => (L.ready h).trans (if_pos ⟨(St.tests.2.1 ..).1, St.tests.1 ..⟩)⟩
/-- The tags that come to the signer at the place n are those that it expects. -/
def Tagged (B : Begun O P) (mu : Bytes) (mute : Finset (Party G)) (n : Fin G.ρ.T) : Prop := ∀ l ∈ P.S.honest.erase (P.S.at n),
  ∑ m with P.S.at m = l, B.tags mu mute m (P.S.at n) = (O.side P n).tagOf (B.last mu mute n) l (P.S.at n)
theorem tagged (B : Begun O P) (mu n) : B.Tagged mu ∅ n := fun l hl => by
  obtain ⟨ne, hl⟩ := mem_erase.1 hl
  obtain ⟨m, rfl, hm⟩ := exists_at_honest hl
  rw [sum_eq_single_of_mem m (by simp) fun m' h ne' => absurd (at_injective _ (mem_filter.1 h).2) ne']
  by_cases h : P.S.at n ∈ G.C.1
  · simp only [tags, Ora.side, Ora.sent, if_pos h, if_neg hm]
    exact if_neg fun c => mem_honest.1 (mem_erase.1 c).2 h
  · simp only [tags, Ora.side, Ora.sent, if_neg h, if_neg hm]
    exact if_pos (mem_erase.2 ⟨ne.symm, mem_honest.2 h⟩)
theorem tagged_zero (B : Begun O P) (h : O.tag = 0) (mu mute n) : B.Tagged mu mute n := fun l _ => by
  have z (m vw i l) : (O.side P m).tagOf vw i l = 0 := by
    unfold Ora.side Ora.tagOf; split_ifs
    exacts [rfl, congrFun (congrFun (congrFun h _) _) _]
  simp only [tags, Ora.sent, z, ite_self, sum_const_zero]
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
theorem Steady.commit {k} (St : Steady D k) (F : O.Fits) (i A gid tk) : O.commit i A gid tk ≠ none :=
  commit_ne F St.draws.2.2 (fun _ _ => St.draws.1 ..) i gid tk
/-- The masks of all signers cancel, and a lone holder has none. -/
theorem masks_sum (label : Dig) : ∑ n, (O.side P n).masks (P.S.at n) P.S label = 0 := by
  rw [← masks_cancel P.S.honest fun i l => O.mask i l label, ← sum_filter_add_sum_filter_not univ fun n => P.S.at n ∈ G.C.1,
    sum_eq_zero fun n h => by simp [Ora.side, (mem_filter.1 h).2, Ora.masks, Ora.crew], zero_add]
  exact sum_bij (fun n _ => P.S.at n) (fun n h => mem_honest.2 (mem_filter.1 h).2) (fun _ _ _ _ e => at_injective _ e)
    (fun _ h => (exists_at_honest h).imp fun _ e => ⟨mem_filter.2 ⟨mem_univ _, e.2⟩, e.1⟩) fun n h => by rw [Ora.side, if_neg (mem_filter.1 h).2]; rfl
theorem masks_zero (h : O.mask = 0) (n label) : (O.side P n).masks (P.S.at n) P.S label = 0 := by
  unfold Ora.side; split_ifs <;> simp [Ora.masks, Ora.crew, h]
theorem masks_alone {S : Signers G} (one : #S.honest = 1) {i} (h : i ∈ S.honest) (label) : O.masks i S label = 0 := by
  have : S.honest.erase i = ∅ := card_eq_zero.1 (by rw [card_erase_of_mem h, one])
  simp [Ora.masks, this]
end RimeCapped.Any.Wit
