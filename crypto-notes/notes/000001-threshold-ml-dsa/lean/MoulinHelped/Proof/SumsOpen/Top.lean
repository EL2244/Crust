import MoulinHelped.Proof.Correct.Fast
import MoulinHelped.Proof.SumsOpen.Notes
open MoulinMajority MoulinHelped.Fast.Witness MoulinHelped.MacField MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.SumsOpen
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Correct
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {s : State G} {cs : List (Crowd G)} {C : Crowd G} {l : List (Note G)} {b : Phase G} {j : Party G}

def Under (s : State G) (j : Party G) (o : OutputShares) (d : Transcript G) (f : Outgoing G OutputShares) (x m : Vals) : Prop := ∃ v ∈ s.fast.pads.lookup d,
  ((j, d), (f.body (additiveShares d.task j o)).sum + v j + x) ∈ s.fast.marks ∧ m = f.shown ((f.body (additiveShares d.task j o)).sum + v j + x)
theorem fast_facts {E : Party G → OutputShares} (T : s.Tidy g cs) (S : s.Shorts g cs) (B : Briefed g s cs) (N : Kept s l) (hC : cs[b.no]? = some C) {S' K}
    (ht : b.d.task = .batch S' b.key K) (h : b.Sent s l E j) : let d₄ : Transcript G := ⟨b.d.task, b.r₁ :: b.d.past⟩
    let d₅ : Transcript G := ⟨b.d.task, b.r₂ :: b.r₁ :: b.d.past⟩; let d₆ : Transcript G := ⟨b.d.task, b.r₃ :: b.r₂ :: b.r₁ :: b.d.past⟩
    let p := C.pool g b.key; let c := C.c' g d₄ b.key; let l := C.live' g d₄ b.key
    let f₁ : Outgoing G OutputShares := sentW p.A (C.ts b.d) (p.on (C.ts b.d)); let f₂ := sentGv b.d.task p.maskedKey c (C.ts b.d) l b.r₁.sum
    let f₃ (i : Party G) := sentAcc b.d.task i c l b.r₂.sum; let f₄ (i : Party G) := sentShut b.d.task i c l b.r₂.sum b.r₃.sum
    C.Under b.d ∧ C.at b.d = 3 ∧ C.Tries b.d ∧ (∀ x ≠ .wideMask, E j x = Function.update (C.E j) .part (C.term g j) x) ∧
      (Under s j (E j) b.d f₁ (b.x₁ j) (b.m₁ j) ∧ Under s j (E j) d₄ f₂ (b.x₂ j) (b.m₂ j) ∧ Under s j (E j) d₅ (f₃ j) (b.x₃ j) (b.m₃ j) ∧
        ((∀ e, ((j, d₅), e) ∈ s.fast.marks → (f₄ j).holds e) → Under s j (E j) d₆ (f₄ j) (b.x₄ j) (b.m₄ j))) ∧
      [b.h₁, b.h₂, b.h₃, b.h₄] = [f₁, f₂, f₃ j, f₄ j].map (fun f => (f.body (b.coordinator E)).sum) ∧ ∀ i ∈ b.d.task.signers ∩ G.corrupt,
        let u (f : Outgoing G OutputShares) (x : Vals) := (f.body (additiveShares b.d.task i (E i))).sum + x
        b.m₁ i = f₁.shown (u f₁ (b.x₁ i)) ∧ b.m₂ i = f₂.shown (u f₂ (b.x₂ i)) ∧ b.m₄ i = (f₄ i).shown (u (f₄ i) (b.x₄ i)) ∧ ∀ k,
          (b.m₃ i k).1 = (u (f₃ i) (b.x₃ i) k).1 ∧
          (k % #b.d.task.signers ≠ (b.d.task.signers.sort (· ≤ ·)).idxOf i → (b.m₃ i k).2 = (u (f₃ i) (b.x₃ i) k).2) := by
  intro d₄ d₅ d₆ p c l' f₁ f₂ f₃ f₄
  obtain ⟨n, a, k, ha, wt, rfl, own, dg, y₁, y₂, y₃, y₄, e₁, e₂, e₃, e₄, lg, sub, hh, bad⟩ := h
  have hC' : cs[a.own.1]? = some C := by rw [own]; exact hC
  have F := fine_of T (List.mem_of_getElem? ha) hC'
  obtain ⟨a₁, h₁, C₁, hC₁, fm, -⟩ := S.waits n k wt
  cases ha.symm.trans h₁; cases hC'.symm.trans hC₁
  have u := F.under.1
  have ct : C.t = b.d.task := by rw [← u.t, dg]
  obtain ⟨ln, len⟩ := B.runs n a ha C hC' fm.1 _ _ _ (ct.trans ht)
  have six : C.at a.transcript = 6 := by rw [← len k wt, lg]; rfl
  have L : b.d.past.length = C.len + 3 := by have := u.length; rw [six, dg] at this; simp only [List.length_cons] at this; omega
  have e3 : a.transcript.upto (C.len + 3) = b.d := by
    rw [dg, Transcript.upto]; simp only [List.length_cons, L, show C.len + 3 + 1 + 1 + 1 - (C.len + 3) = 3 by omega]; rfl
  have e4 : a.transcript.upto (C.len + 4) = d₄ := by
    rw [dg, Transcript.upto]; simp only [List.length_cons, L, show C.len + 3 + 1 + 1 + 1 - (C.len + 4) = 2 by omega]; rfl
  have e5 : a.transcript.upto (C.len + 5) = d₅ := by
    rw [dg, Transcript.upto]; simp only [List.length_cons, L, show C.len + 3 + 1 + 1 + 1 - (C.len + 5) = 1 by omega]; rfl
  have e6 : a.transcript.upto (C.len + 6) = d₆ := by rw [← six, Crowd.upto_at u, dg]
  have u3 : C.Under b.d := e3 ▸ u.upto 3
  have u4 : C.Under d₄ := u3.cons _
  have u5 : C.Under d₅ := u4.cons _
  have a3 : C.at b.d = 3 := e3 ▸ Crowd.at_upto (by omega)
  have a4 : C.at d₄ = 4 := by rw [u3.at_cons, a3]
  have a5 : C.at d₅ = 5 := (u4.at_cons _).trans (by rw [a4])
  have a6 : C.at d₆ = 6 := (u5.at_cons _).trans (by rw [a5])
  have t4 : C.ts d₄ = C.ts b.d := (Crowd.ts_pre (b.d.pre_cons _) a3.ge).symm
  have r4 : C.rep d₄ 4 = b.r₁ := by have := u3.rep_cons b.r₁; rwa [a3] at this
  have r5 : C.rep d₅ 5 = b.r₂ := by have := u4.rep_cons b.r₂; rwa [a4] at this
  have r6 : C.rep d₆ 6 = b.r₃ := by have := u5.rep_cons b.r₃; rwa [a5] at this
  have r5' : C.rep d₆ 5 = b.r₂ := (Crowd.rep_pre (d₅.pre_cons b.r₃) a5.ge (by decide)).symm.trans r5
  have c5 := Crowd.c'_pre (g := g) (key := b.key) (d₄.pre_cons b.r₂) a4.ge
  have c6 := Crowd.c'_pre (C := C) (g := g) (key := b.key) (d₅.pre_cons b.r₃) (by omega)
  have q₁ : y₁.1 = f₁ := by rw [(ln 0 y₁ (by rw [lg]; rfl)).2, e3, Crowd.briefSent, a3]; rfl
  have q₂ : y₂.1 = f₂ := by rw [(ln 1 y₂ (by rw [lg]; rfl)).2, e4, Crowd.briefSent, a4, ct, t4, r4]; rfl
  have q₃ : y₃.1 = f₃ a.party := by rw [(ln 2 y₃ (by rw [lg]; rfl)).2, e5, Crowd.briefSent, a5, ct, r5, ← c5.1, ← c5.2]; rfl
  have q₄ : y₄.1 = f₄ a.party := by rw [(ln 3 y₄ (by rw [lg]; rfl)).2, e6, Crowd.briefSent, a6, ct, r5', r6, ← c6.1, ← c6.2, ← c5.1, ← c5.2]; rfl
  have un {n : Note G} (hn : n ∈ l) {y d} (h1 : n.a.log.head? = some y) (h2 : n.a.party = a.party) (h3 : n.a.own = a.own) (h4 : n.a.transcript = d)
      (h5 : y.1.holds n.last) : Under s a.party (E a.party) d y.1 n.x n.m := by
    obtain ⟨v, hv, m, y', hy', sh⟩ := N.good n hn fun y' hy' => by cases h1.symm.trans hy'; exact h5
    cases h1.symm.trans hy'
    simp only [Note.whole, Note.share, h1, h2, h3, h4, own, Option.elim] at hv m sh
    exact ⟨v, hv, m, sh⟩
  have b1 : (back a 1).transcript = d₅ := by rw [back, dg]; rfl
  have l1 : (back a 1).log.head? = some y₃ := by rw [back, lg]; rfl
  refine ⟨u3, a3, fun _ => ?_, fun x h1 => ?_, ⟨?_, ?_, ?_, fun hd => ?_⟩, ?_, fun i hi => ?_⟩
  · rw [Crowd.ts_pre (d' := a.transcript) (e3 ▸ a.transcript.pre_upto _) a3.ge]; exact F.under.2.2 fm.1.1
  · obtain ⟨u, hu⟩ := F.own
    rw [show E a.party = a.own.2 by rw [own], hu, Pi.add_apply, Pi.single_eq_of_ne h1, add_zero, Crowd.owns, if_pos (.inl fm.1.1)]
  · exact q₁ ▸ un (sub.subset (by simp) : (⟨back a 3, _, _, e₁⟩ : Note G) ∈ l) (by rw [back, lg]; rfl) rfl rfl (by rw [back, dg]; rfl) (by rw [q₁]; trivial)
  · exact q₂ ▸ un (sub.subset (by simp) : (⟨back a 2, _, _, e₂⟩ : Note G) ∈ l) (by rw [back, lg]; rfl) rfl rfl (by rw [back, dg]; rfl) (by rw [q₂]; trivial)
  · exact q₃ ▸ un (sub.subset (by simp) : (⟨back a 1, _, _, e₃⟩ : Note G) ∈ l) l1 rfl rfl b1 (by rw [q₃]; trivial)
  · have o := (List.pairwise_cons.1 (N.order.sublist sub)).1 _ List.mem_cons_self
      (fun y hy => by cases l1.symm.trans hy; rw [q₃]; trivial) rfl (by simp only [back, List.drop_one])
    rw [b1] at o
    exact q₄ ▸ un (sub.subset List.mem_cons_self) (by rw [lg]; rfl) rfl rfl dg (by rw [q₄]; exact hd _ o)
  · rw [hh]; simp only [List.map_cons, List.map_nil, q₁, q₂, q₃, q₄]
  · have := bad i hi
    simp only [q₁, q₂, q₃, q₄] at this
    exact this
theorem one_pad {E : Party G → OutputShares} {d : Transcript G} (N : Kept s l) {f : Party G → Outgoing G OutputShares} {x m : Party G → Vals}
    (h : ∀ j ∈ d.task.signers \ G.corrupt, Under s j (E j) d (f j) (x j) (m j)) : ∃ v : Party G → Vals, ∑ j ∈ d.task.signers \ G.corrupt, v j = 0 ∧
      ∀ j ∈ d.task.signers \ G.corrupt, ((j, d), ((f j).body (additiveShares d.task j (E j))).sum + v j + x j) ∈ s.fast.marks ∧
        m j = (f j).shown (((f j).body (additiveShares d.task j (E j))).sum + v j + x j) := by
  cases e : s.fast.pads.lookup d with
  | none => exact ⟨0, by simp, fun j hj => by obtain ⟨v, hv, -⟩ := h j hj; rw [e] at hv; cases hv⟩
  | some v => exact ⟨v, N.zero _ (Up.lookup_mem e), fun j hj => by obtain ⟨v', hv, p⟩ := h j hj; cases e.symm.trans hv; exact p⟩
theorem sum_open {K : Finset (Party G)} {m u v x : Party G → Vals} (L : Vals →+ Twin) (hv : ∑ j ∈ K \ G.corrupt, v j = 0) (hx : ∑ j ∈ K, x j = 0)
    (hon : ∀ j ∈ K \ G.corrupt, L (m j) = L (u j + v j + x j)) (bad : ∀ j ∈ K ∩ G.corrupt, L (m j) = L (u j + x j)) :
    L (∑ j ∈ K, m j) = L (∑ j ∈ K, u j) := by
  have split (F : Party G → Vals) : ∑ j ∈ K, F j = ∑ j ∈ K \ G.corrupt, F j + ∑ j ∈ K ∩ G.corrupt, F j := by
    rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  rw [split x] at hx
  rw [split m, map_add, map_sum, map_sum, sum_congr rfl hon, sum_congr rfl bad, ← map_sum, ← map_sum, ← map_add, split u]
  simp only [sum_add_distrib, hv, add_zero]
  rw [add_add_add_comm, hx, add_zero]
variable {w : World G} {ds : List (Due G)} {a₀ : PrepRun G} {E : Party G → OutputShares}
theorem fast_tied (hG : G.Ok) (W : Well w g s ds) (B : Briefed g s (w.crowds ds)) (N : Kept s l) {A pick} (H : b.Completed l (w, s) A pick a₀ E) :
    ∃ D, Correct.Tied w ds b.phase E D ∧ ∀ j ∈ b.d.task.parties \ G.corrupt, E j .part = (Up.crowdOf w b.no D).term g j := by
  obtain ⟨D, hD, ct, told, hC, ok, -⟩ := ready_due hG W H.toReady
  obtain ⟨-, S, K, ht⟩ := H.task
  obtain ⟨j₀, hj₀⟩ := (keepers_card hG ok ht).2.2.2
  have F (j) (hj : j ∈ b.d.task.signers \ G.corrupt) := fast_facts W.tidy W.shorts B N hC ht (H.sent j hj)
  have own (j) (hj : j ∈ b.d.task.parties \ G.corrupt) : ∀ x ≠ .wideMask, E j x = Function.update ((Up.crowdOf w b.no D).E j) .part ((Up.crowdOf w b.no D).term g j) x := by
    by_cases k : j ∈ b.d.task.signers
    · exact (F j (mem_sdiff.2 ⟨k, (mem_sdiff.1 hj).2⟩)).2.2.2.1
    · obtain ⟨c, hc, rfl, e, p⟩ := H.deposited j (mem_sdiff.2 ⟨mem_sdiff.2 ⟨(mem_sdiff.1 hj).1, k⟩, (mem_sdiff.1 hj).2⟩)
      obtain ⟨u, hu⟩ := (fine_of W.tidy hc (by rw [e]; exact hC)).own
      intro x hx
      rw [show E c.party = c.own.2 by rw [e], hu, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero, Crowd.owns, if_pos (.inr p)]; rfl
  have F₀ := F j₀ hj₀
  exact ⟨D, ⟨hD, ct, told, F₀.1, F₀.2.1, F₀.2.2.1, fun j hj x h1 h2 => (own j hj x h1).trans (Function.update_of_ne h2 ..)⟩,
    fun j hj => (own j hj .part nofun).trans (Function.update_self ..)⟩
theorem pad_eq (hG : G.Ok) (W : Well w g s ds) {l₀ : Bool} (Gl : Glob g (w, s, l₀)) {A D'} {v : Correct.Phase G} (H : v.Ready (w, s) A a₀) (T : Correct.Tied w ds v E D') :
    (∀ j ∈ v.d.task.parties \ G.corrupt, (w.peerRun a₀.transcript j).isSome ∧ E j .pad = padOver j v.d.task.parties (w.holds a₀.transcript j).streams .online) ∧
    ∑ j ∈ v.d.task.parties \ G.corrupt, padOver j (v.d.task.parties \ G.corrupt) (w.holds a₀.transcript j).streams .online = 0 := by
  obtain ⟨D, κ, hD, hκ, -, -, len, up⟩ := held_due hG W H
  obtain rfl : D = D' := Option.some.inj (hD.symm.trans T.due)
  obtain ⟨aft, S', K', hv⟩ := H.task
  obtain ⟨c, hc⟩ := List.getElem?_of_mem H.passed.1
  obtain ⟨S, key, K, ht⟩ : ∃ S key K, a₀.transcript.task = .batch S key K := by
    rw [aft] at hv
    rcases e : a₀.transcript.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
    · rw [e] at hv; cases hv
    · exact ⟨_, _, _, rfl⟩
    · rw [e] at hv; cases hv
  have old : v.d.task.parties = a₀.transcript.task.holders := by rw [aft, Task.after_old]
  have P := Up.owes_get W.owes hD
  have bt : D.base.task = a₀.transcript.task := by rw [← up]; rfl
  have od {j} (hj : j ∈ v.d.task.parties \ G.corrupt) : j ∈ a₀.transcript.task.parties \ G.corrupt := mem_sdiff.2 ⟨Task.holders_subset _ (old ▸ (mem_sdiff.1 hj).1), (mem_sdiff.1 hj).2⟩
  have zero (j o) : κ.out j o .pad = 0 := by
    by_cases h0 : a₀.transcript.task.slots = 0
    · obtain ⟨y, hy, rfl, -⟩ := plain_form hG W.sane hc hκ ht h0
      have hy' := hy
      rw [Option.mem_def, Plan.trace] at hy'
      split_ifs at hy'
      have : y.1.shared .pad = 0 := by
        refine walk_gives (P := fun out : Outputs Affine => out.shared .pad = 0) _ _ _ _ y hy' ?_
        obtain ⟨K, k, u, T⟩ := K
        simp only [ht, Task.plan]
        unfold batchProgram
        refine gives_bind _ ?_
        rintro ⟨⟨shown, nx, u⟩, coin⟩
        exact .done rfl
      funext k; simp [Plan.ended, Plan.eval, this]
    · obtain ⟨-, -, -, rfl⟩ := (done_iff hG (W.sane.runs c a₀ hc).task.1 h0).1 (((W.sane.runs c a₀ hc).kept κ).1 hκ)
      funext k; simp [ended, outs, eval]
  refine ⟨fun j hj => ?_, Find.pads_cancel_of (o := w.holds a₀.transcript) (fun i hi j hj _ => keys_swap hG W hc hκ ht (od hi) (od hj)) .online⟩
  have hj' : j ∈ (a₀.transcript.task.parties ∪ a₀.transcript.task.receivers) \ G.corrupt := sdiff_subset_sdiff subset_union_left (Subset.refl _) (od hj)
  obtain ⟨e, he, -, l', u, κ', -, raw, f⟩ := P.seats j (bt ▸ hj')
  obtain ⟨e', he', -, -, -, f'⟩ := passed G _ w hG (planned G hG) W.sane a₀ (List.mem_of_getElem? hc) κ hκ j hj'
  have m : w.peerRun D.base j = w.peerRun a₀.transcript j := Up.mate_of_rid w (by rw [← up, Transcript.rid_upto _ P.long.1]) j
  obtain rfl : e = e' := Option.some.inj ((m ▸ he : w.peerRun a₀.transcript j = some e).symm.trans he')
  obtain ⟨cb, h⟩ := List.getElem?_of_mem (mate_spec he').1
  obtain ⟨-, k, fl⟩ := log_flight W.sane.toTidy h (n := D.base.past.length) (List.getElem?_eq_getElem (by simp; omega))
  have e1 := f {} 0 k _ (u ▸ fl)
  have e2 := f' {} 0 k _ (by rw [len, Nat.add_sub_cancel]; exact fl)
  have kp := mem_union_left a₀.transcript.task.receivers (old ▸ (mem_sdiff.1 hj).1)
  rw [if_pos (bt ▸ kp)] at e1; rw [if_pos kp] at e2
  cases e1.symm.trans e2
  have z : (w.committed[v.no]?.elim 0 (·.2 j) : OutputShares) = 0 := by
    cases h : w.committed[v.no]? with
    | none => rfl
    | some y => exact congrFun (Gl.zero y (List.mem_of_getElem? h)) j
  refine ⟨by rw [Option.mem_def.1 he']; rfl, ?_⟩
  rw [T.own j hj .pad nofun nofun]
  show fill D.base.afterCommit.task j _ (D.raw j + w.committed[v.no]?.elim 0 (·.2 j)) _ = _
  rw [T.task, hv, z, add_zero, ← raw]
  simp only [fill, Function.update_of_ne (show Output.pad ≠ .key from nofun), Pi.add_apply, zero, Pi.single_eq_same, zero_add, World.holds,
    Option.mem_def.1 he', Option.elim, Task.padSet, bt, show a₀.transcript.task.receivers = ∅ by rw [ht]; rfl, notMem_empty, if_false, ← old, hv]
theorem padOver_split {s : Finset (Party G)} {i} (hi : i ∈ s \ G.corrupt) (keys u) :
    padOver i s keys u = padOver i (s \ G.corrupt) keys u + padOver i (insert i (s ∩ G.corrupt)) keys u := by
  have ni : i ∉ s ∩ G.corrupt := fun h => (mem_sdiff.1 hi).2 (mem_inter.1 h).2
  rw [padOver, padOver, padOver, if_pos (mem_sdiff.1 hi).1, if_pos hi, if_pos (mem_insert_self ..), erase_insert ni,
    ← sum_union ((disjoint_sdiff_inter s G.corrupt).mono_left (erase_subset ..))]
  refine sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
  by_cases e : j = i
  · subst e; simp [(mem_sdiff.1 hi).2]
  · by_cases c : j ∈ G.corrupt <;> simp [e, c]
theorem pads_open (hG : G.Ok) (W : Well w g s ds) {l₀ : Bool} (Gl : Glob g (w, s, l₀)) {A pick D} (H : b.Completed l (w, s) A pick a₀ E)
    (T : Correct.Tied w ds b.phase E D) : ∑ j ∈ b.d.task.parties, E j .pad = 0 := by
  obtain ⟨h1, h2⟩ := pad_eq hG W Gl H.toReady T
  change ∀ j ∈ b.d.task.parties \ G.corrupt, _ ∧ E j .pad = padOver j b.d.task.parties _ _ at h1
  change ∑ j ∈ b.d.task.parties \ G.corrupt, padOver j (b.d.task.parties \ G.corrupt) _ _ = 0 at h2
  rw [← sdiff_union_inter b.d.task.parties G.corrupt, sum_union (disjoint_sdiff_inter _ _), H.follows.2.2,
    sum_congr rfl fun j hj => (h1 j hj).2.trans (padOver_split hj _ _), sum_add_distrib, h2, zero_add, add_neg_eq_zero]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (h1 j hj).1
  simp only [World.holds, he, Option.elim]
theorem fast_signs (hG : G.Ok) (W : Well w g s ds) (B : Briefed g s (w.crowds ds)) {nl : List (Note G)} (N : Kept s nl) {l₀ : Bool} (Gl : Glob g (w, s, l₀)) (whole : ¬ s.BrokenAt g)
    (H : b.Completed nl (w, s) (g (.a b.key.rho)) (picksAt g b.phase) a₀ E) {p wt} {ok : Prop} (hp : picksAt g b.phase b.τ = some p)
    (hw : b.phase.digits (g (.a b.key.rho)) b.τ = some wt) (tk : b.τ ∈ b.phase.taken (picksAt g b.phase))
    (acc : Accepted g (b.key.pk (g (.a b.key.rho))) b.phase.msg (assemble (b.key.pk (g (.a b.key.rho))) wt p (b.phase.z (picksAt g b.phase) p)) → ok) :
    b.phase.Signs (w, s) (g (.a b.key.rho)) a₀ E p (assemble (b.key.pk (g (.a b.key.rho))) wt p (b.phase.z (picksAt g b.phase) p)) ok := by
  obtain ⟨D, T, part⟩ := fast_tied hG W B N H
  obtain ⟨k, ck, wh, c0, hc⟩ := T.key hG W H.toReady Gl.single whole
  have pad : ∑ j ∈ b.d.task.parties, E j .pad = 0 := pads_open hG W Gl H T
  obtain ⟨aft, S, K, ht⟩ := H.task
  change b.d.task = .batch S b.key K at ht
  have k0 : b.d.task.slots = 0 := (congrArg Task.slots aft).trans (Task.after_k _)
  have hC : (w.crowds ds)[b.no]? = some (Up.crowdOf w b.no D) := by rw [Up.crowds_get, show ds[b.no]? = some D from T.due]; rfl
  have dig := T.digits W H.toReady b.r₁.sum rfl
  have own := T.own; have un := T.under; have at3 := T.three; have tries := T.tries
  change ∀ j ∈ b.d.task.parties \ G.corrupt, ∀ x, x ≠ .wideMask → x ≠ .part → E j x = (Up.crowdOf w b.no D).E j x at own
  have ts : b.phase.attempts = (Up.crowdOf w b.no D).ts b.d := ts_eq un at3
  have msg : b.phase.msg = (Up.crowdOf w b.no D).msg b.d := by rw [Phase.msg, head_eq un at3]; rfl
  change (Up.crowdOf w b.no D).Under b.d at un; change (Up.crowdOf w b.no D).at b.d = 3 at at3; change (Up.crowdOf w b.no D).Tries b.d at tries
  have ct : (Up.crowdOf w b.no D).t = b.d.task := T.task
  change b.phase.digits _ = tildes ((Up.crowdOf w b.no D).pool g b.key) ((Up.crowdOf w b.no D).ts b.d) _ at dig
  have cr := W.tidy.crowds.2 _ _ hC
  generalize Up.crowdOf w b.no D = C at *
  have ok' : b.d.task.Ok := ct ▸ W.tidy.ok hC
  have hold := Task.holders_plain k0
  obtain ⟨cc, fit⟩ := W.fits C (List.mem_of_getElem? hC) (by rw [ct, ht])
  let c' (m : ℕ) : OutputShares := Function.update (cc m) .key (ck m)
  have on (j) (hj : j ∈ b.d.task.parties \ G.corrupt) (x) (hx : x = .macKeys ∨ x = .key ∨ ∃ τ, x = .nonce τ ∨ x = .cross τ ∨ x = .noise τ) :
      E j x = curve b.d.task.f (c' · x) (G.point j) := by
    by_cases e : x = .key
    · subst e; simp only [c', Function.update_self]; exact hc j hj
    · have n : x ≠ .pad ∧ x ≠ .wideMask ∧ x ≠ .part := by rcases hx with rfl | rfl | ⟨τ, rfl | rfl | rfl⟩ <;> exact ⟨nofun, nofun, nofun⟩
      simp only [c', Function.update_of_ne e]
      rw [own j hj x n.2.1 n.2.2, fit j (ct ▸ hj) x n.1 n.2.1 e, ct]
  have tot (x) (hx : x = .macKeys ∨ x = .key ∨ ∃ τ, x = .nonce τ ∨ x = .cross τ ∨ x = .noise τ) : secretOf b.d.task.parties b.d.task.f E x = c' 0 x :=
    (curve_total hG ok' (by rw [ht]; rfl) (c := (c' · x)) (.name x) fun j hj => on j hj x hx).symm
  have on' (j) (hj : j ∈ b.d.task.parties) (x) (hx : x = .macKeys ∨ x = .key ∨ ∃ τ, x = .nonce τ ∨ x = .cross τ ∨ x = .noise τ) :
      E j x = curve b.d.task.f (c' · x) (G.point j) := by
    by_cases cj : j ∈ G.corrupt
    · have sub := coreOf_subset b.d.task.parties b.d.task.f
      rw [H.follows.1 j (mem_inter.2 ⟨hj, cj⟩) x hx, ← through_curve (x := G.point) (s := coreOf b.d.task.parties b.d.task.f)
        ((old_injOn hG ok').mono fun j hj => (mem_sdiff.1 (sub hj)).1) (fun a _ => (point_le hG a).2)
        (coreOf_card (honest_more hG ok' (by rw [ht]; rfl))).ge, MoulinMajority.through, MoulinMajority.through, Finset.sum_apply]
      exact sum_congr rfl fun i hi => congrArg (MoulinMajority.weight G.point _ i (G.point j) • ·) (on i (sub hi) x hx)
    · exact on j (mem_sdiff.2 ⟨hj, cj⟩) x hx
  let d₄ : Transcript G := ⟨b.d.task, b.r₁ :: b.d.past⟩
  have F (j) (hj : j ∈ b.d.task.signers \ G.corrupt) := (fast_facts W.tidy W.shorts B N hC ht (H.sent j hj)).2.2.2.2
  have pk : picksAt g b.phase = C.pick' g d₄ b.key := by
    have r4 : C.rep d₄ 4 = b.r₁ := by have := un.rep_cons b.r₁; rwa [at3] at this
    have e := Crowd.rep_pre (C := C) (b.d.pre_cons b.r₁) at3.ge (by decide)
    rw [Crowd.pick', ← Crowd.mu_congr g _ e, ← Crowd.ts_congr e, r4, ← dig, Crowd.mu, ← msg, ct]; rfl
  have live : b.phase.taken (picksAt g b.phase) = (C.ts b.d).filter (C.c' g d₄ b.key · ≠ none) := by
    refine (List.filter_eq_self.2 fun _ _ => decide_eq_true rfl).trans ?_
    rw [ts, pk]; congr 1; funext τ; simp [Crowd.c']
  have live' : C.live' g d₄ b.key = (C.ts b.d).filter (C.c' g d₄ b.key · ≠ none) := by
    rw [Crowd.live', ← Crowd.ts_pre (b.d.pre_cons b.r₁) at3.ge]
  obtain ⟨j₀, hj₀⟩ := (keepers_card hG ok' ht).2.2.2
  have term' (j) (hj : j ∈ b.d.task.parties) : E j .part = depositShare b.d.task j (C.pool g b.key) (E j) := by
    by_cases cj : j ∈ G.corrupt
    · obtain ⟨c, hc, no, q, hq, e⟩ := H.follows.2.1
      obtain ⟨-, -, -, S₁, key₁, K₁, h₁, -, qA, qd, -⟩ := (fine_of W.tidy hc (by rw [no]; exact hC)).kept q hq
      cases h₁.symm.trans (ct.trans ht)
      rw [e j (mem_inter.2 ⟨hj, cj⟩)]
      simp only [depositShare, depositProducts, attemptProducts, qA, qd]
    · have hj' := mem_sdiff.2 ⟨hj, cj⟩
      rw [part j hj', Gap.term_alike _ _ _ fun x h1 h2 => own j hj' x h2 h1]
      unfold Crowd.term; rw [ct, ht]
  have rep (F : Party G → OutputShares → Vals) : replied b.d.task (C.pool g b.key) E j₀ F =
      ∑ i ∈ b.d.task.signers, F i (additiveShares b.d.task i (E i)) + F j₀ (b.coordinator E) := by
    have e : hubKeep b.d.task (C.pool g b.key) E = b.coordinator E := funext fun x => by
      rw [hubKeep, FastPhase.coordinator, hold, sum_congr rfl fun j hj => term' j (mem_sdiff.1 hj).1]
    rw [replied, e]
    refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
    rw [keeperKeep, ← term' i (Task.keepers_old _ hi), Function.update_eq_self]
  obtain ⟨h1, h2, h3, h4⟩ := complete G b.d.task (C.pool g b.key) c' E (C.ts b.d) (C.c' g d₄ b.key) j₀ hG ok'
    ⟨_, _, _, ht, by rw [ht] at k0; exact k0⟩
    (fun τ hτ => ct ▸ cr.2.2.2.2 τ (Option.isSome_iff_ne_none.2 ((tries ⟨by rw [ct, ht], at3.ge⟩).2.2 τ hτ)))
    (fun j hj x hx => (on' j (hold ▸ hj) x hx).trans (by simp [curve, Finset.sum_apply])) (hold ▸ pad)
  simp only [rep] at h1 h3 h4
  set l := (C.ts b.d).filter (C.c' g d₄ b.key · ≠ none)
  simp only [show C.live' g ⟨b.d.task, b.r₁ :: b.d.past⟩ b.key = l from live', show C.c' g ⟨b.d.task, b.r₁ :: b.d.past⟩ b.key = C.c' g d₄ b.key from rfl] at F
  obtain ⟨-, hh, bad⟩ := F j₀ hj₀
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hh
  have full {d : Transcript G} (hd : d.task = b.d.task) {l' n x st} {m z : Party G → Vals} (hz : ∑ j ∈ b.d.task.signers, z j = 0)
      (h : ∀ j ∈ d.task.signers \ G.corrupt, Under s j (E j) d (briefSent l' n x st (fun _ => False) fun _ => True) (z j) (m j))
      (h' : ∀ j ∈ b.d.task.signers ∩ G.corrupt, m j = (briefSent (G := G) l' n x st (fun _ => False) fun _ => True).shown
        (((briefSent (G := G) l' n x st (fun _ => False) fun _ => True).body (additiveShares b.d.task j (E j))).sum + z j)) : ∑ j ∈ b.d.task.signers, m j =
      ∑ j ∈ b.d.task.signers, ((briefSent (G := G) l' n x st (fun _ => False) fun _ => True).body (additiveShares b.d.task j (E j))).sum := by
    obtain ⟨v, hv, h⟩ := one_pad N (f := fun _ => briefSent l' n x st (fun _ => False) fun _ => True) h
    rw [hd] at hv h
    funext i
    have at' (t : Twin) (hL : ∀ v, Correct.place i t ((briefSent (G := G) l' n x st (fun _ => False) fun _ => True).shown v) = Correct.place i t v) :=
      sum_open (m := m) (u := fun j => ((briefSent (G := G) l' n x st (fun _ => False) fun _ => True).body (additiveShares b.d.task j (E j))).sum)
        (Correct.place i t) hv hz (fun j hj => by rw [(h j hj).2, hL]) fun j hj => by rw [h' j hj, hL]
    have out (j) (hj : j ∈ b.d.task.signers) : (¬ i < n.1 * l'.length → (m j i).1 = 0) ∧ (¬ i < n.2 * l'.length → (m j i).2 = 0) := by
      by_cases cj : j ∈ G.corrupt
      · rw [h' j (mem_inter.2 ⟨hj, cj⟩)]; exact ⟨fun h => if_neg h, fun h => if_neg h⟩
      · rw [(h j (mem_sdiff.2 ⟨hj, cj⟩)).2]; exact ⟨fun h => if_neg h, fun h => if_neg h⟩
    refine Prod.ext ?_ ?_
    · by_cases lt : i < n.1 * l'.length
      · have := congrArg Prod.fst (at' (1, 0) fun v => by simp [Correct.place, briefSent, cut, lt, Prod.ext_iff])
        simpa only [Correct.place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_mul, one_mul] using this
      · simp only [Finset.sum_apply, Prod.fst_sum]
        exact sum_congr rfl fun j hj => ((out j hj).1 lt).trans (if_neg lt).symm
    · by_cases lt : i < n.2 * l'.length
      · have := congrArg Prod.snd (at' (0, 1) fun v => by simp [Correct.place, briefSent, cut, lt, Prod.ext_iff])
        simpa only [Correct.place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_mul, one_mul] using this
      · simp only [Finset.sum_apply, Prod.snd_sum]
        exact sum_congr rfl fun j hj => ((out j hj).2 lt).trans (if_neg lt).symm
  have ew := H.sums.1.trans (congrArg₂ (· + ·) (full rfl (H.named _ (by simp)) (fun j hj => (F j hj).1.1) fun j hj => (bad j hj).1) hh.1)
  have ex := H.sums.2.1.trans (congrArg₂ (· + ·) (full (d := d₄) rfl (H.named _ (by simp)) (fun j hj => (F j hj).1.2.1)
    fun j hj => (bad j hj).2.1) hh.2.1)
  change b.r₁.sum = ∑ i ∈ b.d.task.signers, ((sentW (G := G) (C.pool g b.key).A (C.ts b.d) ((C.pool g b.key).on (C.ts b.d))).body (additiveShares b.d.task i (E i))).sum + _ at ew
  change b.r₂.sum = ∑ i ∈ b.d.task.signers, ((sentGv b.d.task (C.pool g b.key).maskedKey (C.c' g d₄ b.key) (C.ts b.d) l b.r₁.sum).body (additiveShares b.d.task i (E i))).sum + _ at ex
  simp only [← ew] at h1 h3 h4
  simp only [← ex] at h3 h4
  obtain ⟨v₃, z₃, p₃⟩ := one_pad (d := ⟨b.d.task, b.r₂ :: b.r₁ :: b.d.past⟩) N (f := fun i => sentAcc b.d.task i (C.c' g d₄ b.key) l b.r₂.sum)
    fun j hj => (F j hj).1.2.2.1
  dsimp only at z₃ p₃
  have formed (j) (hj : j ∈ b.d.task.signers \ G.corrupt) := (F j hj).1.2.2.2 fun e he k hk => by
    obtain rfl := List.inj_on_of_nodup_map W.shorts.once he (p₃ j hj).1 rfl |> Prod.mk.inj |>.2
    have idx {i} (hi : i ∈ b.d.task.signers) (ne : i ≠ j) : k % #b.d.task.signers ≠ (b.d.task.signers.sort (· ≤ ·)).idxOf i := fun e =>
      ne ((List.idxOf_inj ((mem_sort _).2 hi)).1 (e.symm.trans hk.2))
    have := congrArg Prod.snd (sum_open (K := b.d.task.signers) (m := Function.update b.m₃ j (_ + v₃ j + b.x₃ j))
      (u := fun i => ((sentAcc b.d.task i (C.c' g d₄ b.key) l b.r₂.sum).body (additiveShares b.d.task i (E i))).sum) (Correct.place k (0, 1)) z₃ (H.named b.x₃ (by simp))
      (fun i hi => by
        by_cases e : i = j
        · rw [e, Function.update_self]
        · rw [Function.update_of_ne e, (p₃ i hi).2]
          simp [Correct.place, sentAcc, briefSent, cut, hk.1, ownAt, idx (mem_sdiff.1 hi).1 e, Prod.ext_iff])
      fun i hi => by
        have e : i ≠ j := fun e => (mem_sdiff.1 hj).2 (e ▸ (mem_inter.1 hi).2)
        rw [Function.update_of_ne e]
        exact Prod.ext (by simp [Correct.place]) (congrArg (1 * ·) (((bad i hi).2.2.2 k).2 (idx (mem_inter.1 hi).1 e))))
    simp only [Correct.place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_mul, one_mul] at this
    rw [sum_update_of_mem (mem_sdiff.1 hj).1] at this
    have own : (b.m₃ j k).2 = 0 := by rw [(p₃ j hj).2]; simp [sentAcc, briefSent, cut, hk.1, hk]
    have y := h3 k hk.1
    rw [Pi.add_apply, Prod.snd_add, ← this, ← hh.2.2.1] at y
    rw [H.sums.2.2, ← add_sum_erase _ _ (mem_sdiff.1 hj).1, ← y, sdiff_singleton_eq_erase]
    simp only [Pi.add_apply, Prod.snd_add, own]; ring
  obtain ⟨v₄, z₄, p₄⟩ := one_pad (d := ⟨b.d.task, b.r₃ :: b.r₂ :: b.r₁ :: b.d.past⟩) N
    (f := fun i => sentShut b.d.task i (C.c' g d₄ b.key) l b.r₂.sum b.r₃.sum) formed
  dsimp only at z₄ p₄
  have mem : b.τ ∈ l := live ▸ tk
  have hc' : C.c' g d₄ b.key b.τ = some p.c := by rw [Crowd.c', ← pk, hp]; rfl
  refine signs_at H.toReady wh ((tot .key (.inr (.inl rfl))).trans ((Function.update_self ..).trans c0)) hp hw
    (ts ▸ (List.mem_filter.1 mem).1) (fun i => ?_) (fun i => ?_) acc
  · show (b.r₁.sum (1536 * b.phase.attempts.idxOf b.τ + i)).2 = imageOf _ (fun k => (secretOf b.d.task.parties b.d.task.f E (.nonce b.τ) k).2) i
    rw [ts, h1 _ (List.mem_filter.1 mem).1 _ i.2, imaged, nth_fin, tot _ (.inr (.inr ⟨_, .inl rfl⟩))]; rfl
  · have := h4 b.τ mem (by
      rw [show gvOf l b.r₂.sum b.τ = some (b.r₂.sum (l.idxOf b.τ)).1 by rw [gvOf, (idxOf?_get mem).1]; rfl, Option.getD_some,
        ← tot _ (.inr (.inr ⟨b.τ, .inr (.inr rfl)⟩)), ← live]; exact H.passes) i
    rw [hc', Option.getD_some, ← tot _ (.inr (.inr ⟨_, .inl rfl⟩)), ← tot _ (.inr (.inl rfl))] at this
    refine Eq.trans ?_ this
    show ((((∑ j ∈ b.d.task.signers, b.m₄ j + b.h₄) (1280 * (b.phase.taken (picksAt g b.phase)).idxOf b.τ + i)).1.val : ℕ) : Fq) = _
    rw [live]
    have idx := List.idxOf_lt_length_of_mem mem
    have lt : 1280 * l.idxOf b.τ + i.val < 1280 * l.length := Correct.place_lt idx i.2
    have ey : (MacField.element b.r₃.sum (l.idxOf b.τ)).1 = (MacField.element (∑ i ∈ b.d.task.signers, ((sentAcc b.d.task i (C.c' g d₄ b.key) l b.r₂.sum).body
        (additiveShares b.d.task i (E i))).sum + ((sentAcc b.d.task j₀ (C.c' g d₄ b.key) l b.r₂.sum).body (b.coordinator E)).sum) (l.idxOf b.τ)).1 := by
      refine congrArg ofCoords (funext fun a => ?_)
      have la : 4 * l.idxOf b.τ + a.val < 4 * l.length := Correct.place_lt idx a.2
      have := congrArg Prod.fst (sum_open (K := b.d.task.signers) (m := b.m₃)
        (u := fun i => ((sentAcc b.d.task i (C.c' g d₄ b.key) l b.r₂.sum).body (additiveShares b.d.task i (E i))).sum) (Correct.place (4 * l.idxOf b.τ + a) (1, 0)) z₃
        (H.named b.x₃ (by simp)) (fun i hi => by rw [(p₃ i hi).2]; simp [Correct.place, sentAcc, briefSent, cut, la, Prod.ext_iff])
        fun i hi => Prod.ext (congrArg (1 * ·) ((bad i hi).2.2.2 _).1) (by simp [Correct.place]))
      simp only [Correct.place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_mul, one_mul] at this
      show (b.r₃.sum (4 * l.idxOf b.τ + a)).1 = _
      rw [H.sums.2.2, hh.2.2.1, Pi.add_apply, Prod.fst_add, this]; rfl
    have := congrArg Prod.fst (sum_open (K := b.d.task.signers) (m := b.m₄)
      (u := fun i => ((sentShut b.d.task i (C.c' g d₄ b.key) l b.r₂.sum b.r₃.sum).body (additiveShares b.d.task i (E i))).sum) (Correct.place (1280 * l.idxOf b.τ + i) (1, 0)) z₄
      (H.named b.x₄ (by simp)) (fun j hj => by rw [(p₄ j hj).2]; simp [Correct.place, sentShut, briefSent, cut, lt, Prod.ext_iff])
      fun j hj => by rw [(bad j hj).2.2.1]; simp [Correct.place, sentShut, briefSent, cut, lt, Prod.ext_iff])
    simp only [Correct.place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_mul, one_mul] at this
    refine congrArg (fun x : Moulin.Fp => ((x.val : ℕ) : Fq)) ?_
    rw [Pi.add_apply, Prod.fst_add, this, hh.2.2.2]
    simp only [sentShut, briefSent, Pi.add_apply, Prod.fst_add, Finset.sum_apply, Prod.fst_sum, cut, if_pos lt,
      byTry_at _ (idxOf?_get mem).2 (show i.val < 1280 from i.2), shut_congr _ _ _ ey]
theorem besideCorrupt : BesideCorrupt := fun G A hG => by
  constructor
  · refine (noted_le hG _ A true fun g b z l hz N kept whole => by_contra fun h => ?_).trans_eq (by simp only [if_true]; ring)
    obtain ⟨p, wt, ok, hp, hw, tk, acc, a, o, H, bad⟩ := fails_spec h
    obtain ⟨ds, W, B, -⟩ := inv hG (briefed_carried hG) hz kept
    exact bad (fast_signs hG W B N (glob hG (planned G hG) hz) (whole rfl) H hp hw tk acc)
  · refine (noted_le hG _ A false fun g b z l hz N kept _ => by_contra fun h => ?_).trans_eq (by simp)
    obtain ⟨p, wt, ok, hp, hw, tk, acc, a, o, H, bad⟩ := fails_spec h
    obtain ⟨ds, W, B, D'⟩ := inv hG (briefed_carried hG) hz kept
    obtain ⟨D, T, -⟩ := fast_tied hG W B N H
    exact bad (lifts_of hG W T (glob hG (planned G hG) hz) kept D' H.toReady (List.mem_filter.1 (List.mem_filter.1 tk).1).1)
theorem claims : Claims := ⟨padsCancel, besideCorrupt⟩
end MoulinHelped.SumsOpen
