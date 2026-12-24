import Gyre.Records.Quantum.Proof.FollowPoints
import Gyre.Records.Quantum.Proof.FollowTail
import Gyre.Keyed.Quantum.Proof.FollowTest
/-! # Follows: the move test -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay set_get set_same set_self)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

/-- The drive of a test, where the process is the one at its number. -/
theorem drive_test [Inhabited π.kem.EK] (enc mat Γ H E) (keys : Public p.N π) (s : State p π) (n D h w t a) :
    drive enc mat Γ H E keys (.test n D h w t a) s = (s.procs[n]?).elim (pure ({}, s)) fun x => x.batch.elim (pure ({}, s)) fun b =>
      if x.halted ∨ x.seen.isSome then pure ({}, s) else
        (fun y => (y.1, { s with procs := s.procs.set n y.2 })) <$> test enc mat x b D h w t a := by
  unfold drive; simp only [Move.proc]
  cases s.procs[n]? <;> rfl
section Update
variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
/-- One process changes on all three sides. -/
theorem Rel.update (R : Rel T z ω u v) {n x x'} (hx : u.1.state.procs[n]? = some x) (hx' : v.1.state.procs[n]? = some x')
    (xn xn' : Proc p π) (yn : Late.Proc (kinds p π)) (bk : Book p.N π) (l' : Log p π) (lg)
    (e₁ : xn' = { xn with s1 := xn'.s1, mine := xn'.mine, points := xn'.points })
    (e₂ : xn.party = x.party ∧ xn.duty = x.duty ∧ xn.batch = x.batch ∧ xn.own = x.own) (e₃ : xn'.mine = x'.mine) (hl : u.2 ⊆ l')
    (ns : x.seen = none) (tw : Twins l' { v.2 with procs := v.2.procs.set n yn, log := lg } xn yn)
    (pads : ∀ b ∈ xn.batch, ∀ V ∈ xn.seen, ∀ i ∈ V.D, i ∈ p.C → yn.pads i = padKey T z (nth ω.2) ((3 : Stage) = 3) u.1 xn b.sid i)
    (backed : ∀ V ∈ xn.seen, ∀ msg, .message msg ∈ V.rest → Backed u.1.state.approved xn msg) :
    Rel T z ω ({ u.1 with state := { u.1.state with procs := u.1.state.procs.set n xn }, book := bk }, l')
      ({ v.1 with state := { v.1.state with procs := v.1.state.procs.set n xn' }, book := bk }, { v.2 with procs := v.2.procs.set n yn, log := lg }) := by
  have G : Later u.1.state.procs (u.1.state.procs.set n xn) :=
    .set hx e₂.1 e₂.2.1 (fun b hb => e₂.2.2.1.trans hb) fun ⟨_, q, _⟩ => by rw [ns] at q; cases q
  have en : xn.num = x.num := by funext i; unfold Proc.num; rw [e₂.2.1]
  refine { R with
    state := by rw [R.state]
    shadows := ?_, book := rfl, streams := ?_, length := by simp [R.length], procs := ?_, first := R.first_later G
    gifts := fun g hg => (R.gifts g hg).later G rfl, pads := ?_, backed := ?_, filled := ?_ }
  · exact forall₂_set R.shadows n e₁
  · intro m y hy
    rcases set_get hy with ⟨rfl, rfl, -⟩ | ⟨-, hy⟩
    · rw [en, e₂.1, e₂.2.1, e₂.2.2.1]; exact R.streams m x hx
    · exact R.streams m y hy
  · intro m y hy
    rcases set_get hy with ⟨rfl, rfl, hn⟩ | ⟨ne, hy⟩
    · exact ⟨yn, by rw [List.getElem?_set_self']; simp [R.length, hn], tw⟩
    · obtain ⟨y', a, b⟩ := R.procs m y hy
      exact ⟨y', by rwa [List.getElem?_set_ne (Ne.symm ne)], b.disk rfl rfl hl⟩
  · intro m y y' hy hy'
    rcases set_get hy with ⟨rfl, rfl, -⟩ | ⟨ne, hy⟩
    · rcases set_get hy' with ⟨-, rfl, -⟩ | ⟨ne', -⟩
      · exact fun b hb V hs i hi hC => (pads b hb V hs i hi hC).trans (padKey_congr ..)
      · exact (ne' rfl).elim
    · rcases set_get hy' with ⟨e, -, -⟩ | ⟨-, hy'⟩
      · exact (ne e).elim
      · exact fun b hb V hs i hi hC => (R.pads m y y' hy hy' b hb V hs i hi hC).trans (padKey_congr ..)
  · intro y hy
    rcases List.mem_or_eq_of_mem_set hy with h | rfl
    · exact R.backed y h
    · exact backed
  · intro m y y' hy hy'
    rcases set_get hy with ⟨rfl, rfl, -⟩ | ⟨ne, hy⟩
    · rcases set_get hy' with ⟨-, rfl, -⟩ | ⟨ne', -⟩
      · rw [en, e₂.1, e₂.2.1, e₂.2.2.1, e₂.2.2.2, e₃]; exact R.filled m x x' hx hx'
      · exact (ne' rfl).elim
    · rcases set_get hy' with ⟨e, -, -⟩ | ⟨-, hy'⟩
      · exact (ne e).elim
      · exact R.filled m y y' hy hy'
end Update
theorem walk_map {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π} (f : α → β) (c : Code p π α) (b l) :
    walk T z ν inlaid m (f <$> c) b l = (fun r => (f r.1, r.2)) <$> walk T z ν inlaid m c b l := by
  unfold walk; rw [serve_map]
theorem keys_eq (T : Table p π) (z ω) {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)} (R : Rel T z ω u v) (x : Proc p π) (s₁ mi pt) (b w a) :
    keysV (cut T v.2) z 0 True v.1 { x with s1 := s₁, mine := mi, points := pt } b w a = keysV T z (nth ω.2) True u.1 x b w a := by
  funext i; unfold keysV; cases w i with
  | none => rfl
  | some e =>
    have r₁ (s K ct sid i l κ) : rd (cut T v.2) z 0 True v.1 (.mask s K ct sid i l κ) = rd T z (nth ω.2) True u.1 (.mask s K ct sid i l κ) :=
      rd_cut T z 0 (nth ω.2) True True v.1 u.1 v.2 _ R.dealt trivial
    have r₂ (k sid i l) : rd (cut T v.2) z 0 True v.1 (.kappa k sid i l) = rd T z (nth ω.2) True u.1 (.kappa k sid i l) :=
      rd_cut T z 0 (nth ω.2) True True v.1 u.1 v.2 _ R.dealt trivial
    simp only [Option.elim, unmaskV, r₂]
    rw [r₁]; rfl
theorem loggedAfter_sub (T : Table p π) {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (X : Fin n → Node p π) (l : Log p π) :
    l ⊆ loggedAfter T P X l := by
  unfold loggedAfter
  generalize (List.finRange n).filter (fun k => decide (P k)) = L
  induction L generalizing l with
  | nil => exact List.Subset.refl _
  | cons k L ih => exact List.Subset.trans (List.subset_cons_self _ _) (ih _)
theorem step_test : Step.Test := by
  intro p π _ T z ω enc mat Γ G H E ⟨_, hr, _, he⟩ hz hω n D h w t a u v hc ht S R
  refine mirrors_of T z ω enc mat Γ H E _ hc ht ?_
  rw [moveAt_plain _ trivial]
  have same : Rel T z ω ({ u.1 with state := u.1.state, book := u.1.book }, u.2) (v.1, v.2) := R
  rcases hx : u.1.state.procs[n]? with _ | x
  · have hx' : v.1.state.procs[n]? = none := by
      rw [List.getElem?_eq_none_iff, ← R.shadows.length_eq]; exact List.getElem?_eq_none_iff.1 hx
    unfold mimic; simp only [Move.proc, hx']
    rw [shadowed_plain _ trivial _ _ _ [], drive_test, drive_test, hx, hx']
    exact Cp.pure fun _ => ⟨rfl, same⟩
  obtain ⟨s₁, mi, pt, hx'⟩ := R.shadow hx
  set x' : Proc p π := { x with s1 := s₁, mine := mi, points := pt } with ex'
  rw [sim_test hx']
  have quiet (hd : drive enc mat Γ H E z.public (.test n D h w t a) u.1.state = pure ({}, u.1.state))
      (hd' : drive enc mat Γ H E z.public (.test n D h w t a) v.1.state = pure ({}, v.1.state)) :
      Cp (fun y y' => ¬ Clash y.2.2 → y.1 = y'.1.1 ∧ Rel T z ω y.2 (y'.1.2, y'.2))
        ((fun y => (y.1.1, { u.1 with state := y.1.2, book := y.2.1 }, y.2.2)) <$>
          walk T z (nth ω.2) True u.1 (drive enc mat Γ H E z.public (.test n D h w t a) u.1.state) u.1.book u.2)
        (walk (cut T v.2) z 0 True v.1 (drive enc mat Γ H E z.public (.test n D h w t a) v.1.state) v.1.book [] >>= fun r =>
          sim T z ω mat Γ H E (testTail z v.1 x' n D h w (r.1.1, { v.1 with state := r.1.2, book := r.2.1 })) v.2) := by
    rw [hd, hd', walk_pure, walk_pure, pure_bind, tail_same (x' := x') hx' ⟨rfl, rfl⟩]
    exact Cp.pure fun _ => ⟨rfl, same⟩
  rcases hb : x.batch with _ | b
  · exact quiet (by rw [drive_test, hx]; simp [hb]) (by rw [drive_test, hx']; simp [ex', hb])
  by_cases hq : x.halted ∨ x.seen.isSome
  · exact quiet (by rw [drive_test, hx]; simp [hb, hq]) (by rw [drive_test, hx']; simp [ex', hb, hq])
  clear quiet same
  rw [eq_self (3 : Stage)] at S
  have hxC : x.party ∉ p.C := (S.procs n x hx).honest.1
  rw [drive_test, drive_test, hx, hx', Option.elim_some, Option.elim_some, show x'.batch = some b from hb, Option.elim_some, Option.elim_some,
    if_neg hq, if_neg (by exact hq), walk_map, walk_map, Functor.map_map, bind_map_left]
  have sg : signedV (cut T v.2) z enc v.1.book x'.duty.who b.sid h t = signedV T z enc u.1.book x.duty.who b.sid h t := by rw [R.book]; rfl
  have ke : keysV (cut T v.2) z 0 True v.1 x' b w a = keysV T z (nth ω.2) True u.1 x b w a := keys_eq T z ω R x s₁ mi pt b w a
  have la : lateV (cut T v.2) z 0 True v.1 x' b w a = lateV T z (nth ω.2) True u.1 x b w a := by unfold lateV; rw [ke]
  obtain ⟨y, hy, tw⟩ := R.procs n x hx
  have ns : x.seen = none := by simpa using (not_or.1 hq).2
  have ny : y.seen = none := by have := tw.seen; rw [ns] at this; simpa using this
  have qL : ¬ (y.halted ∨ y.seen.isSome) := by rw [tw.halted, ny]; simpa [ns] using hq
  have hB : y.batch = some (b.sid, b.M) := by rw [tw.batch, hb]; rfl
  have idle (xn xn' : Proc p π) (bk l') (sub : u.2 ⊆ l') (e₁ : xn' = { xn with s1 := xn'.s1, mine := xn'.mine, points := xn'.points })
      (e₂ : xn = { x with objected := xn.objected, keys := xn.keys, halted := xn.halted }) (e₃ : xn'.mine = mi) (lg) :
      Rel T z ω ({ u.1 with state := { u.1.state with procs := u.1.state.procs.set n xn }, book := bk }, l')
        ({ v.1 with state := { v.1.state with procs := v.1.state.procs.set n xn' }, book := bk },
          { v.2 with procs := v.2.procs.set n { y with halted := xn.halted }, log := lg }) := by
    refine R.update hx hx' xn xn' _ bk l' lg e₁ (by rw [e₂]; exact ⟨rfl, rfl, rfl, rfl⟩) e₃ sub ns ?_ (by rw [e₂]; simp [ns]) (by rw [e₂]; simp [ns])
    have tw' := tw.disk (s' := { v.2 with procs := v.2.procs.set n { y with halted := xn.halted }, log := lg }) rfl rfl sub
    rw [e₂]
    exact { tw' with halted := rfl }
  have stay (xn xn' : Proc p π) (bk l') (sub : u.2 ⊆ l') (e₁ : xn' = { xn with s1 := xn'.s1, mine := xn'.mine, points := xn'.points })
      (e₂ : xn = { x with objected := xn.objected }) (e₃ : xn'.mine = mi) :
      Rel T z ω ({ u.1 with state := { u.1.state with procs := u.1.state.procs.set n xn }, book := bk }, l')
        ({ v.1 with state := { v.1.state with procs := v.1.state.procs.set n xn' }, book := bk }, v.2) := by
    have := idle xn xn' bk l' sub e₁ (by rw [e₂]) e₃ v.2.log
    rwa [show xn.halted = y.halted by rw [e₂, tw.halted], set_same hy] at this
  by_cases hA : signedV T z enc u.1.book x.duty.who b.sid h t ∧ formV T x b D h w ∧ (lateV T z (nth ω.2) True u.1 x b w a).Nonempty
  · obtain ⟨l₁, s₁', e₁⟩ := test_late T z (nth ω.2) True enc mat u.1 u.1.book x b D h w t a hxC hA.1 hA.2.1 hA.2.2 u.2
    obtain ⟨l₂, -, e₂⟩ := test_late (cut T v.2) z 0 True enc mat v.1 v.1.book x' b D h w t a hxC (sg ▸ hA.1) hA.2.1 (la ▸ hA.2.2) []
    rw [e₁, e₂, la, R.book]
    simp only [_root_.map_bind, map_pure, LawfulMonad.bind_assoc, pure_bind]
    refine Cp.same _ fun σ => ?_
    rw [tail_same (x := x') (n := n) (x' := { x' with objected := x'.objected ∪ lateV T z (nth ω.2) True u.1 x b w a }) (by exact set_self hx') ⟨rfl, rfl⟩]
    exact Cp.pure fun _ => ⟨rfl, stay _ _ _ _ (List.Subset.trans s₁'.subset (loggedAfter_sub ..)) rfl rfl rfl⟩
  obtain ⟨l₁, e₁, s₁', lg⟩ := test_quiet T z (nth ω.2) True enc mat u.1 u.1.book x b D h w t a hA u.2
  obtain ⟨l₂, e₂, -⟩ := test_quiet (cut T v.2) z 0 True enc mat v.1 v.1.book x' b D h w t a (by rw [sg, la]; exact hA) []
  rw [e₁, e₂, map_pure, pure_bind, R.book]
  by_cases cl : Clash l₁
  · exact Cp.of_leaves _ (Q := fun y => Clash y.2.2) cl fun _ _ a b => (b a).elim
  have sub := s₁'.subset
  rw [R.book] at sg
  unfold quietOut
  rw [sg]
  by_cases hs : signedV T z enc u.1.book x.duty.who b.sid h t
  swap
  · rw [if_pos hs, if_pos hs, tail_same (set_self hx') ⟨rfl, rfl⟩]
    exact Cp.pure fun _ => ⟨rfl, stay _ _ _ _ sub rfl rfl rfl⟩
  rw [if_neg (not_not.2 hs), if_neg (not_not.2 hs)]
  have af : After T u.2 l₁ (testA x b h w) := ⟨s₁', fun e he => lg.1 e ⟨hs, he⟩, lg.2⟩
  by_cases ho : formV T x b D h w
  swap
  · rw [if_pos ho]; erw [if_pos ho]
    obtain ⟨lg', e⟩ := tail_halt (T := T) (z := z) (m := v.1) (D := D) (h := h) (w := w) (ω := ω) (mat := mat) (Γ := Γ) (H := H) (E := E) (x := x')
      (y := ({}, { v.1 with state := { v.1.state with procs := v.1.state.procs.set n { x' with halted := true } }, book := u.1.book }))
      (set_self hx') hb hq rfl hy hB qL
    rw [e]
    exact Cp.pure fun _ => ⟨rfl, idle _ _ _ _ sub rfl rfl rfl lg'⟩
  rw [if_neg (not_not.2 ho)]; erw [if_neg (not_not.2 ho)]
  have pi := pass_iff R S hr s₁ mi pt hz he hx hx' hb af cl hs ho ke
  by_cases ps : passV T z (nth ω.2) True u.1 x b D h w a
  swap
  · rw [if_neg ps, if_neg (mt pi.1 ps), ke]
    obtain ⟨lg', e⟩ := tail_halt (T := T) (z := z) (m := v.1) (D := D) (h := h) (w := w) (ω := ω) (mat := mat) (Γ := Γ) (H := H) (E := E) (x := x')
      (y := ({}, { v.1 with state := { v.1.state with procs := v.1.state.procs.set n { x' with keys := keysV T z (nth ω.2) True u.1 x b w a, halted := true } }, book := u.1.book }))
      (set_self hx') hb hq rfl hy hB qL
    rw [e]
    exact Cp.pure fun _ => ⟨rfl, idle _ _ _ _ sub rfl rfl rfl lg'⟩
  rw [if_pos ps, if_pos (pi.2 ps)]
  obtain ⟨lg', e⟩ := tail_seen (T := T) (z := z) (m := v.1) (D := D) (h := h) (w := w) (ω := ω) (mat := mat) (Γ := Γ) (H := H) (E := E) (x := x')
    (y := ({}, { v.1 with state := { v.1.state with procs := v.1.state.procs.set n (seenOut (cut T v.2) z 0 True mat v.1 x' b D h w a) }, book := u.1.book }))
    (set_self hx') hb hq (not_or.1 hq).1 rfl ⟨rfl, rfl, rfl⟩ hy hB
  rw [e]
  refine Cp.pure fun _ => ⟨rfl, ?_⟩
  have lp := late_points (mat := mat) R S hr s₁ mi pt hz he hx hx' hb af cl hs ho ke hω hy ps
  have kk : (seenOut (cut T v.2) z 0 True mat v.1 x' b D h w a).keys = keysV T z (nth ω.2) True u.1 x b w a := ke
  rw [kk, testL, if_neg qL, if_pos]
  swap
  · refine ⟨tw.party ▸ ho.1.1, tw.com ▸ ho.1.2.1, fun i => ?_⟩
    have op := ho.1.2.2.2 i
    rw [lp i]
    rcases hk : h i with _ | k <;> rw [hk] at op
    · rw [if_neg op.1]; rfl
    · rw [if_pos op.1, if_pos op.1]; exact ⟨by simpa [listed] using op.2.1, rfl⟩
  refine R.update hx hx' (seenOut T z (nth ω.2) True mat u.1 x b D h w a) _ _ _ l₁ lg' ?_ ⟨rfl, rfl, rfl, rfl⟩ rfl sub ns ?_ ?_ ?_
  · unfold seenOut; rw [ke]; rfl
  · have tw' := tw.disk (s' := { v.2 with procs := v.2.procs.set n (seenL T z mat ω.1 v.2 y b.sid b.M D (fun i => (h i).map head')
      (fun i => (w i).bind fun e => (keysV T z (nth ω.2) True u.1 x b w a i).map (e, ·))
      fun i => if i ∉ D then 0 else padKey (cut T v.2) z 0 True v.1 (seenOut (cut T v.2) z 0 True mat v.1 x' b D h w a) b.sid i), log := lg' })
      rfl rfl sub
    refine { tw' with seen := ?_, points := funext fun i => ?_, views := fun c hc => ?_ }
    · have : dig T z mat (.first b.sid y.job.com (Late.count (κ := kinds p π) b.M) D (fun i => (h i).map head')
          ((format mat z.public).aux y.named)) =
          T.hash (.first b.sid (numbers x.duty.who.com D) (lines x.duty.who.com h (matV T mat x))) := by
        have hh : (fun i => ((h i).map (head' (π := π))).map fun k => (⟨k.digests, k.sums⟩ : Head p)) = h := funext fun i => by cases h i <;> rfl
        unfold matV
        rw [tw.named, tw.com, keyOf]
        cases x.duty.job <;> exact congrArg (fun a => T.hash (.first b.sid _ (lines _ a _))) hh
      simp only [seenL, seenOut, this, Option.map_some]
    · show (vL T z mat ω.1 v.2 y b.sid b.M _ _ i).getD 0 = pointsV T z (nth ω.2) True u.1 x b w a i
      rw [lp i]
      split
      · rfl
      · rename_i hi
        have op := ho.1.2.2.2 i
        rcases hk : h i with _ | k <;> rw [hk] at op
        · simp only [pointsV, keysV, op.2, Option.elim]
          exact (if_neg fun e => hi (by rw [e]; exact ho.1.1)).symm
        · exact (hi op.1).elim
    · have := tw.views c hc; rwa [ny] at this
  · rintro b' hb' V ⟨⟩ i hi -
    obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
    refine (if_neg (not_not.2 hi)).trans ?_
    unfold padKey
    rw [kk, rd_cut T z 0 (nth ω.2) True ((3 : Stage) = 3) v.1 u.1 v.2 _ R.dealt trivial, rd_cut T z 0 (nth ω.2) True ((3 : Stage) = 3) v.1 u.1 v.2 _ R.dealt trivial]
    rfl
  · rintro V ⟨⟩ msg hm; cases hm
end Gyre.Records.Typed.Lifted
