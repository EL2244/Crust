import Gyre.Records.Quantum.Proof.FollowGift
/-! # The move receive of Follows

A newcomer of game 3 finds under the gift of an honest giver the share that was noted, which is the slice of the vector that the late game
keeps. The task that the giver signed names the records and the key, so the late game finds the same resharing and the path of the old sharing. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type} [Inhabited π.kem.EK]
variable {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}

omit [Inhabited π.kem.EK] in
/-- The list of digests only grows. -/
theorem walk_keeps_log {ν i m} (c : Code p π α) (b l) : Leaves (fun y => l ⊆ y.2.2) (walk T z ν i m c b l) := by
  induction c generalizing b l with
  | ret a => exact List.Subset.refl _
  | draw q k ih => exact fun r => ih r b l
  | ask x k ih =>
    refine Late.leaves_seq (c := hostC T z ν i m x (b, l)) (P := fun y => l ⊆ y.2.2) ?_ fun y hy => Engine.leaves_mono (fun _ => List.Subset.trans hy) (ih y.1 y.2.1 y.2.2)
    rcases x with x | x
    · exact Engine.leaves_bind_all _ fun _ => List.Subset.refl _
    · cases x <;> first | exact List.Subset.refl _ | exact List.subset_cons_self _ _
variable {j : Party p} {who c : Record p π} {key : Rho × Vec 6 Fq} {links : Sigs p π} {sid V : Digest} {gifts : Gifts p π} {cs : Unread} {l₁ : Log p π}
theorem welcome_find {κ : Late.Kinds p} {s : Late.State κ} {k a sid V J} (h : j ∉ p.C ∧ j ∈ (κ.next k).members ∧ (κ.com k).Fit ∧
    J ⊆ (κ.com k).members ∧ ∀ i ∈ J, i ∈ p.C ∨ (s.gift i sid V).isSome) {y} (hy : y ∈ s.procs)
    (q : y.party ∈ J ∧ y.job = .reshare k a ∧ y.batch.map (·.1) = some sid) :
    ∃ y ∈ s.procs, y.job = .reshare k a ∧ y.batch.map (·.1) = some sid ∧ s.welcome j (.reshare k a) sid V J = y.line.map (k, ·) := by
  simp only [Late.State.welcome]
  erw [if_pos h]
  rcases e : List.find? _ s.procs with _ | y₀
  · exact (List.find?_eq_none.1 e y hy (decide_eq_true q)).elim
  · have := List.find?_some e
    exact ⟨y₀, List.mem_of_find?_eq_some e, (of_decide_eq_true this).2.1, (of_decide_eq_true this).2.2, rfl⟩
omit [Inhabited π.kem.EK] in
theorem welcomeV_cut (s b σ disk) : welcomeV (cut T s) z enc b σ disk j who key c links sid V gifts cs =
    welcomeV T z enc b σ disk j who key c links sid V gifts cs := by
  delta welcomeV goodV soundV movedV recordV purposeV; rw [cut_hash]
section Arrival
variable {ν : ℕ → Digest} {i₀ : Prop} (S : Sound T z ν i₀ enc u.1 u.2) (R : Rel T z ω u v) (he : Function.Injective enc) (hz : Apart z)
  (hν : Nonces p ν) (af : After T u.2 l₁ (welcomeA T who key c sid V gifts cs)) (hc : ¬ Clash l₁) (sw : Seated z.public who) (sc : Seated z.public c)
  {a : Arrival p π} (ha : welcomeV T z enc u.1.book u.1.state.seeds (u.1.state.disk.map (·.1)) j who key c links sid V gifts cs = some a)
include S R he hz hν af hc sw sc ha
/-- The newcomer finds under the gift of an honest giver the slice of the vector that the late game keeps. -/
theorem honest_giver {i} (hi : i ∉ p.C) (h : (a.gifts i).isSome) : ∃ w, v.2.gift i sid V = some w ∧
    ∀ k : Fin (5 * 256), ((gotV T z ν i₀ u.1 a j who.com c.com sid V i).getD []).getD k 0 = (slice w j).getD k 0 := by
  have sub := af.1.subset
  obtain ⟨hC, hj, -, -, -, N, -, hs, -⟩ := S.arrival he af hc sc subset_rfl ha
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨x, D, job, e₁, e₂, -, -, -, -, ⟨-, -, ⟨k₀, e₀, d, hd, s₁, s₂⟩, -⟩, -, ⟨t, -, ct⟩, got⟩ := S.giver he af hc sw sc subset_rfl ha hz hi hg
  obtain ⟨n, hn, -⟩ := S.fine D.1
  obtain ⟨b, hb, rfl⟩ := D.batch
  obtain ⟨y, hy, tw⟩ := R.procs n x hn
  obtain ⟨a', ha', b', hb', sy⟩ := forall₂_left tw.said hd
  cases hb.symm.trans hb'
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (tw.gave _ job b hb V e₀
    (List.mem_map.2 ⟨a', ha', says_shares sub hc (sub s₂) (sub s₁) sy⟩))
  rw [D.2.1] at hw
  refine ⟨w, hw, fun k => ?_⟩
  obtain ⟨⟨o, w'⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 hw
  obtain rfl : o = (i, b.sid, V) := by simpa using List.find?_some hf
  obtain ⟨x', dl, -, -, noted⟩ := R.gifts _ (List.mem_of_find?_eq_some hf)
  cases S.dealer_eq hν (fun q => hc (q.mono sub)) dl D
  subst e₁ e₂
  have := sent_member (z := z) N.ok w' hj g.2.1 k
  rw [if_pos ⟨hC, t, a.slot, S.kem hs, ct.symm⟩, ← show u.1.gifts _ = _ from noted, D.2.1] at this
  rw [← this, got]
  simp only [Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, dif_pos]; rfl
/-- With an honest giver, the late game finds the resharing, the path of the old sharing and the same vectors. -/
theorem arrives {i} (hi : i ∉ p.C) (h : (a.gifts i).isSome) (s ν') : ∃ old,
    v.2.welcome j (.reshare (who, some c, cs) c.origin) sid V {i | (a.gifts i).isSome} = some ((who, some c, cs), old) ∧
    (∀ s1, Paired (a.held, s1) ⟨j, .moved (T.hash (.name sid V (T.hash (.key old.key.1 old.key.2)))) old (who, some c, cs) sid V, s1⟩) ∧
    ∀ i, (a.gifts i).isSome → ∀ k : Fin (5 * 256), ((gotV T z ν i₀ u.1 a j who.com c.com sid V i).getD []).getD k 0 =
      (if i ∈ p.C then (gotV (cut T s) z ν' i₀ v.1 a j who.com c.com sid V i).getD [] else slice ((v.2.gift i sid V).getD []) j).getD k 0 := by
  have hc₀ : ¬ Clash u.2 := fun q => hc (q.mono af.1.subset)
  have G := fun i => honest_giver S R he hz hν af hc sw sc ha (i := i)
  obtain ⟨hC, hj, -, fit, -, -, -, -, -, -, mem, root, ft, held⟩ := S.arrival he af hc sc subset_rfl ha
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨x, D, job, e₁, e₂, ek, -, er, ef, -⟩ := S.giver he af hc sw sc subset_rfl ha hz hi hg
  obtain ⟨n, hx, -⟩ := S.fine D.1
  obtain ⟨b, hb, rfl⟩ := D.batch
  obtain ⟨y, hy, tw⟩ := R.procs n x hx
  obtain ⟨y₀, hy₀, j₀, b₀, wel⟩ := welcome_find (s := v.2) (k := (who, some c, cs)) (a := c.origin) (J := {i | (a.gifts i).isSome})
    ⟨hC, hj, fit, fun i hi => mem i (mem_filter.1 hi).2, fun i hi => or_iff_not_imp_left.2 fun hC => by
      obtain ⟨w, hw, -⟩ := G i hC (mem_filter.1 hi).2; rw [hw]; rfl⟩ (List.mem_of_getElem? hy)
    (by simp [tw.party, tw.job, tw.batch, hb, h, job', job, e₁, e₂, D.2.1])
  obtain ⟨n₀, hn₀⟩ := List.getElem?_of_mem hy₀
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, u.1.state.procs[n₀]? = some x₀ := ⟨_, List.getElem?_eq_getElem (R.length ▸ (List.getElem?_eq_some_iff.1 hn₀).1)⟩
  obtain ⟨y', hy', tw₀⟩ := R.procs n₀ x₀ hx₀
  cases hn₀.symm.trans hy'
  have m₀ := List.mem_of_getElem? hx₀
  rw [tw₀.batch, Option.map_map] at b₀
  obtain ⟨-, same, task, -⟩ := S.peer hc₀ D.1 hb ⟨m₀, rfl, b₀⟩
  obtain ⟨r₀, f₀⟩ := S.root_eq hc₀ m₀ D.1 task
  obtain ⟨k', -, line, -, rt, ft'⟩ := tw₀.line c.origin (by rw [j₀]; rfl)
  have ek' : k'.line.key = key := by
    have := tw₀.named
    rw [Late.Face.named, line, keyOf, (job'_reshare (tw₀.job.symm.trans j₀)).1, same.key] at this
    exact (Option.some.inj this).trans ek
  refine ⟨k'.line, ?_, fun s1 => ?_, fun i' h' k => ?_⟩
  · rw [wel, line]; rfl
  · rw [held] at er ef ⊢
    rw [ek']
    exact ⟨rfl, rfl, ek', rfl, rfl, rt.trans (r₀.trans er.symm), by rw [show ft = _ from ef, ← f₀]; exact and_congr_left' ft'⟩
  split
  · rename_i hC
    refine congrArg (fun f => (((a.gifts i').map f).getD []).getD k 0) (funext fun g => ?_)
    refine congrArg (fun y : Long => List.ofFn fun k => g.2.2 k - nth y k) (rd_cut_give T z ν' ν i₀ v.1 u.1 s _ _ _ _ _ _ ?_).symm
    rw [R.blank, ← e₁, S.gifts_zero (a := (b.sid, num x.duty.who.com i')) (S.not_dealt hc₀ D.1 hb (e₁ ▸ mem i' h') hC)]; rfl
  · obtain ⟨w, hw, q⟩ := G i' ‹_› h'
    rw [hw]; exact q k
end Arrival
/-- With no honest giver, the late game finds no resharing. -/
theorem no_welcome {ν i₀} (S : Sound T z ν i₀ enc u.1 u.2) (R : Rel T z ω u v) {J : Finset (Party p)} (h : ∀ i ∈ J, i ∈ p.C) (job) :
    v.2.welcome j job sid V J = none := by
  unfold Late.State.welcome
  split; swap; · rfl
  split; swap; · rfl
  rw [List.find?_eq_none.2 fun y hy q => ?_]; · rfl
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hy
  obtain ⟨x, hx⟩ : ∃ x, u.1.state.procs[n]? = some x := ⟨_, List.getElem?_eq_getElem (R.length ▸ (List.getElem?_eq_some_iff.1 hn).1)⟩
  obtain ⟨y', hy', tw⟩ := R.procs n x hx
  cases hn.symm.trans hy'
  simp only [decide_eq_true_eq] at q
  exact (S.procs n x hx).honest.1 (tw.party ▸ h _ q.1)
theorem lq_receive (s : Late.State (kinds p π)) (job J w) : LQuiet T z mat
    (Late.drive (format mat z.public) Γ H E plainHook ω (.receive j job sid V J w) s ())
    (((s.welcome j job sid V J).bind fun o => (pick job.com J fun i => if i ∈ p.C then w i else slice ((s.gift i sid V).getD []) j).map fun a =>
      ([1], { s with disk := s.disk ++ [⟨j, .moved (T.hash (.name sid V (T.hash (.key o.2.key.1 o.2.key.2)))) o.2 o.1 sid V, a⟩] }, ())).getD
      ([], s, ())) := by
  simp only [Late.drive]
  rcases s.welcome j job sid V J with _ | ⟨c, old⟩
  · exact .pure _
  dsimp only [Option.bind_some]
  cases pick job.com J fun i => if i ∈ p.C then w i else slice ((s.gift i sid V).getD []) j
  · exact .pure _
  · exact ((LQuiet.hash _).map _).map _
theorem step_receive : Step.Receive := by
  intro p π _ T z ω enc mat Γ G H E hF hz hν j who key c links sid V gifts cs u v hc ht S R
  refine mirrors_of T z ω enc mat Γ H E _ hc ht ?_
  have seeds : v.1.state.seeds = u.1.state.seeds := by rw [R.state]
  have S' : Sound T z (nth ω.2) True enc u.1 u.2 := by rwa [eq_self] at S
  rw [moveAt_plain _ trivial]
  simp only [drive, mimic]
  obtain ⟨l₁, a₁, e₁⟩ := (gives_welcome (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := u.1) (b := u.1.book) enc u.1.state.seeds
    (u.1.state.disk.map (·.1)) j (who.seated z.public) key (c.seated z.public) links sid V gifts cs).walk u.2
  have g₁ := gives_welcome (T := cut T v.2) (z := z) (ν := 0) (inlaid := True) (m := v.1) (b := v.1.book) enc v.1.state.seeds
    (v.1.state.disk.map (·.1)) j (who.seated z.public) key (c.seated z.public) links sid V gifts cs
  rw [welcomeV_cut, show welcomeV T z enc v.1.book v.1.state.seeds (v.1.state.disk.map (·.1)) =
    welcomeV T z enc u.1.book u.1.state.seeds (u.1.state.disk.map (·.1)) by rw [R.book, seeds, R.shares]] at g₁
  generalize ha : welcomeV T z enc u.1.book u.1.state.seeds (u.1.state.disk.map (·.1)) j (who.seated z.public) key (c.seated z.public) links sid V
    gifts cs = o at a₁ e₁ g₁
  rw [e₁, sim_gives T z ω mat Γ H E g₁]
  by_cases hc₁ : Clash l₁
  · exact Cp.of_leaves _ (Q := fun y => Clash y.2.2) (Late.leaves_seq (walk_keeps_log _ _ _) fun _ h => hc₁.mono h) fun _ _ a b => (b a).elim
  rcases o with _ | a
  · exact Cp.pure fun _ => ⟨rfl, R.mono_log a₁.1.subset⟩
  rw [if_pos Option.isSome_some] at a₁
  obtain ⟨l₂, a₂, e₂⟩ := (gives_got (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := u.1) (b := u.1.book) a j (who.seated z.public).com
    (c.seated z.public).com sid V).walk l₁
  dsimp only
  rw [e₂, sim_gives T z ω mat Γ H E (gives_got (T := cut T v.2) (z := z) (ν := 0) (inlaid := True) (m := v.1) (b := v.1.book) a j
    (who.seated z.public).com (c.seated z.public).com sid V)]
  have eJ (T' ν') (m : Mem p π) : ({i | (gotV T' z ν' True m a j (who.seated z.public).com (c.seated z.public).com sid V i).isSome} : Finset (Party p)) =
      ({i | (a.gifts i).isSome} : Finset (Party p)) := by simp only [gotV, Option.isSome_map]
  dsimp only
  rw [eJ, eJ]
  obtain ⟨ll, q⟩ := lq_receive (T := T) (z := z) (mat := mat) (Γ := Γ) (H := H) (E := E) (ω := ω) (j := j) (sid := sid) (V := V) v.2
    (.reshare (who.seated z.public, some (c.seated z.public), cs) (c.seated z.public).origin) {i | (a.gifts i).isSome}
    (fun i => (gotV (cut T v.2) z 0 True v.1 a j (who.seated z.public).com (c.seated z.public).com sid V i).getD []) v.2.log
  have sub := (a₁.1.trans a₂.1).subset
  obtain ⟨hC, -, -, fit, -, -, -, -, -, -, mem, _, _, held⟩ := S.arrival hF.2.2.2 a₁ hc₁ (seated_sheet _ c) subset_rfl ha
  have idle : Rel T z ω (u.1, l₂) (v.1, { v.2 with log := ll }) := by
    have := R.flags (bk := v.1.book) (l₂ := ll) sub
    rwa [show ({ u.1 with book := v.1.book } : Mem p π) = u.1 by rw [R.book]] at this
  by_cases hg : ∃ i ∉ p.C, (a.gifts i).isSome
  swap
  · rw [no_welcome S R fun i hi => by_contra fun hC => hg ⟨i, hC, (mem_filter.1 hi).2⟩, Option.bind_none, Option.getD_none] at q
    rw [sim_bind, sim_ideal, q, map_pure, pure_bind]
    rcases hp : pick _ _ _ with _ | s1
    · exact Cp.pure fun _ => ⟨rfl, idle⟩
    obtain ⟨i, hi, hC⟩ := Moving.pick_honest fit (fun i hi => mem i (mem_filter.1 hi).2) hp
    exact (hg ⟨i, hC, (mem_filter.1 hi).2⟩).elim
  obtain ⟨i, hi, hg⟩ := hg
  obtain ⟨old, e, pr, same⟩ := arrives S' R hF.2.2.2 hz (apart_of hν) a₁ hc₁ (seated_sheet _ who) (seated_sheet _ c) ha hi hg v.2 0
  rw [e, Option.bind_some] at q
  erw [← Reshare.pick_congr (c := (who.seated z.public).com) fun i hi => same i (mem_filter.1 hi).2] at q
  rw [sim_bind, sim_ideal, q, map_pure, pure_bind]
  generalize pick (who.seated z.public).com _ _ = o
  rcases o with _ | s1
  · exact Cp.pure fun _ => ⟨rfl, idle⟩
  have hj : a.held.party ∉ p.C := by rw [held]; exact hC
  simp only [Option.map_some, Option.getD_some, face, reduceCtorEq, List.cons_ne_nil, if_false, receipt, Functor.map_map]
  rw [map_eq_pure_bind _ (signOn ..), walk_signOn enc hj, sim_bind, sim_run T z ω mat Γ H E _ _ _ _ [], map_eq_pure_bind _ (signOn ..),
    walk_signOn enc hj, R.book]
  simp only [_root_.map_bind, LawfulMonad.bind_assoc, walk_pure, map_pure, pure_bind, sim_pure]
  exact Cp.same _ fun σ => Cp.pure fun _ => ⟨rfl, (R.keep (d := [(a.held, s1)]) (d' := [(a.held, 0)]) sub rfl (.cons (pr s1) .nil)).flags
    (List.subset_cons_self _ _)⟩
end Gyre.Records.Typed.Lifted
