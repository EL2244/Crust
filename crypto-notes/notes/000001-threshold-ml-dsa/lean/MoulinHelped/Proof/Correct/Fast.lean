import MoulinHelped.Model.CorrectFast
import MoulinHelped.Proof.Correct.Top
import MoulinHelped.Witness.Fast.Complete
open MoulinMajority MoulinHelped.Fast.Witness MoulinHelped.MacField MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Correct
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
variable {G : Setup} {g : Oracles} {s s' : State G} {cs : List (Crowd G)} {C : Crowd G} {a a' : OnlineRun G} {c : ℕ}

def Line (g : Oracles) (C : Crowd G) (key : KeyInfo) (a : OnlineRun G) : Prop :=
  ∀ n y, a.log.reverse[n]? = some y → n + 3 ≤ C.at a.transcript ∧ y.1 = C.briefSent g a.party (a.transcript.upto (C.len + (n + 3))) key
structure Briefed (g : Oracles) (s : State G) (cs : List (Crowd G)) : Prop where
  runs : ∀ (c : ℕ) a, s.runs[c]? = some a → ∀ C, cs[a.own.1]? = some C → C.Short a.transcript → ∀ S key K, C.t = .batch S key K →
    Line g C key a ∧ ∀ k, (c, k) ∈ s.fast.waits → a.log.length + 2 = C.at a.transcript
  pads : ∀ x ∈ s.fast.pads, ∑ j ∈ x.1.task.signers \ G.corrupt, x.2 j = 0
namespace Briefed
variable (B : Briefed g s cs)
include B
theorem keep (side : s'.fast = s.fast) (new : ∀ (c : ℕ) a, s'.runs[c]? = some a → ∀ C, cs[a.own.1]? = some C → C.Short a.transcript → s.runs[c]? = some a) :
    Briefed g s' cs := ⟨fun c a h C hC sh => side ▸ B.runs c a (new c a h C hC sh) C hC sh, side ▸ B.pads⟩
theorem set (hC : cs[a'.own.1]? = some C) (n : ¬ C.Short a'.transcript) (runs : s'.runs = s.runs.set c a') (side : s'.fast = s.fast) : Briefed g s' cs :=
  B.keep side fun c' b h C' hC' sh => by
    rw [runs, List.getElem?_set] at h
    split_ifs at h
    · cases h; exact absurd (Option.some.inj (hC.symm.trans hC') ▸ sh) n
    · exact h
theorem add (hC : cs[a.own.1]? = some C) (n : ¬ C.Short a.transcript) (runs : s'.runs = s.runs ++ [a]) (side : s'.fast = s.fast) : Briefed g s' cs :=
  B.keep side fun c' b h C' hC' sh => by
    rw [runs, List.getElem?_append] at h
    split_ifs at h
    · exact h
    · cases List.mem_singleton.1 (List.mem_of_getElem? h); exact absurd (Option.some.inj (hC.symm.trans hC') ▸ sh) n
theorem ends (h : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) (n : ¬ C.Short a.transcript) (p) : Briefed g (s.ends g c a p).2 cs := by
  have r := called_runs g s a p
  have e : (s.called g a p).fast = s.fast := dids_side _ s
  unfold State.ends; dsimp only; split
  · rename_i f k _
    exact B.set (a' := { a with wait := some k, log := (f, f.body a.own.2) :: a.log }) hC n (by rw [← r]; rfl) e
  · rename_i b _
    exact B.set (a' := a.ready b) hC n (by
      show List.modify _ _ _ = _
      rw [r, List.modify_eq_set_getElem?, h]; rfl) e
  · exact B.keep e fun _ _ h _ _ _ => r ▸ h
theorem brief (wide : Bool → X Vals) {S key K} (h : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C) (ht : C.t = .batch S key K)
    (u : C.Under a.transcript) (sh : C.Short a.transcript) (len : a.log.length + 3 = C.at a.transcript) (x : Vals) :
    ∀ y ∈ (fixed g (State.fastSettle (plainHooks wide) c x (C.brief g a.party a.transcript key) s)).support, Briefed g y.2 cs := by
  intro y hy
  have r := called_runs g s a (C.brief g a.party a.transcript key)
  have e : (s.called g a (C.brief g a.party a.transcript key)).fast = s.fast := dids_side _ s
  replace B : Briefed g (s.called g a (C.brief g a.party a.transcript key)) cs := B.keep e fun _ _ h _ _ _ => r ▸ h
  rw [fixed_brief g (fun _ => rfl) x _ s h] at hy
  rw [← r] at h
  generalize s.called g a (C.brief g a.party a.transcript key) = s at B h hy
  split at hy
  · rename_i f k hd
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    have P : z.2.runs = s.runs ∧ z.2.fast.waits = s.fast.waits ∧ ∀ x ∈ z.2.fast.pads, ∑ j ∈ x.1.task.signers \ G.corrupt, x.2 j = 0 := by
      change z ∈ (fixed g (State.padded a f x s)).support at hz
      unfold State.padded at hz
      dsimp only at hz
      split_ifs at hz
      · rw [fixed_bind, PMF.mem_support_bind_iff] at hz
        obtain ⟨v, hv, hz⟩ := hz
        cases (PMF.mem_support_pure_iff ..).1 hz
        refine ⟨rfl, rfl, List.forall_mem_cons.2 ⟨?_, B.pads⟩⟩
        cases e : s.fast.pads.lookup a.transcript with
        | some v' => rw [e] at hv; cases (PMF.mem_support_pure_iff ..).1 hv; exact B.pads _ (Up.lookup_mem e)
        | none =>
          rw [e, Option.elim, fixed_map] at hv
          obtain ⟨π, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
          exact Find.pads_cancel_of (o := fun j => ⟨fun i => (π j i, π i j), 0, 0⟩) (fun _ _ _ _ _ => rfl) .online
      · cases (PMF.mem_support_pure_iff ..).1 hz; exact ⟨rfl, rfl, B.pads⟩
    refine ⟨fun c' b hb C' hC' sh' S' key' K' ht' => ?_, P.2.2⟩
    simp only [State.flew, P.1, P.2.1, List.getElem?_set] at hb ⊢
    split_ifs at hb with e' e''
    · cases hb; subst e'; cases hC.symm.trans hC'; cases ht.symm.trans ht'
      refine ⟨fun n y hy => ?_, fun _ _ => by simp only [List.length_cons]; omega⟩
      rw [List.reverse_cons, List.getElem?_append] at hy
      split_ifs at hy with lt
      · exact (B.runs c a h C hC sh _ _ _ ht).1 n y hy
      · obtain ⟨rfl, n0⟩ : y = (f, { sum := z.1 }) ∧ n = a.log.length := by
          have := List.mem_singleton.1 (List.mem_of_getElem? hy)
          have l := (List.getElem?_eq_some_iff.1 hy).1
          simp only [List.length_reverse, List.length_singleton] at l lt
          exact ⟨this, by omega⟩
        exact ⟨by dsimp only; omega, by dsimp only; rw [n0, len, Crowd.upto_at u]; exact (Crowd.brief_fly hd).1⟩
    · obtain ⟨h1, h2⟩ := B.runs c' b hb C' hC' sh' _ _ _ ht'
      exact ⟨h1, fun k' m => h2 k' ((List.mem_cons.1 m).resolve_left fun x => e' (Prod.mk.inj x).1.symm)⟩
  · cases (PMF.mem_support_pure_iff ..).1 hy; exact B
theorem answer (hG : G.Ok) (T : s.Tidy g cs) (S : s.Shorts g cs) (wide : Bool → X Vals) (x : OnlineMove G) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide) x s)).support, Briefed g r.2 cs := by
  have same {β : Type} {y : β} {s' : State G} (h : Briefed g s' cs) : ∀ r ∈ (fixed g (pure (y, s') : X _)).support, Briefed g r.2 cs :=
    fun r hr => by rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr]; exact h
  have goes {c a p C} {s' : State G} (ha : s'.runs[c]? = some a) (B' : Briefed g s' cs) (hC : cs[a.own.1]? = some C) (n : ¬ C.Short a.transcript) :
      ∀ r ∈ (fixed g (State.settle (plainHooks wide) c p s')).support, Briefed g r.2 cs := fun r hr => by
    rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; rw [hr]; exact B'.ends ha hC n p
  cases x with
  | ora z => exact same B
  | look => exact same B
  | peek c r => rw [fixed_peek]; exact same B
  | next c r p =>
    rw [answer_next]; split
    · exact same B
    · rename_i a ha
      split
      · exact same B
      all_goals
        rename_i h; obtain ⟨k, hk⟩ := take_wait h
        obtain ⟨C, hC, n, -⟩ := Up.took_long T S ha hk r
        have B' := B.set (s' := s.put c (OnlineRun.took a r)) (a' := OnlineRun.took a r) hC n rfl rfl
      exacts [same B', goes (put_get ha _) B' hC n]
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same B
    · rename_i a ha; split
      · rename_i pool hk; split_ifs with o
        · obtain ⟨C, hC, F⟩ := T.runs a (List.mem_of_getElem? ha)
          have n := ((truth G g s cs hG T a (List.mem_of_getElem? ha) C hC).2 pool ts msg hk o.1 o.2.1 o.2.2.1).2.1.long
          exact goes (waved_get ..) ((B.set (s' := s.put c (OnlineRun.left a pool ts)) (a' := OnlineRun.left a pool ts) hC (F.kept pool hk).1.long rfl rfl).add
            (a := OnlineRun.wave a ts msg) hC n rfl rfl) hC n
        · exact same B
      · exact same B
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact same B
    · rename_i a ha; split
      · rename_i pool hk; split_ifs with o
        · obtain ⟨C, hC, F⟩ := T.runs a (List.mem_of_getElem? ha)
          obtain ⟨S', key, K, ht, sh, -, -, -, e, -⟩ := brief_opens T S (msg := msg) ha hC hk o.1 o.2
          obtain ⟨re, two, -⟩ := F.kept pool hk
          rw [e]
          refine Briefed.brief (s := s.briefed c a pool ts msg) ⟨fun c' b hb C' hC' sh' S₁ key₁ K₁ ht' => ?_, B.pads⟩ wide (briefed_get ..) hC ht
            (re.under.cons _) sh (by show 0 + 3 = C.at ⟨a.transcript.task, _ :: a.transcript.past⟩; rw [re.under.at_cons, two]) x
          simp only [State.briefed, List.getElem?_append] at hb
          split_ifs at hb with lt
          · exact (B.set (s' := s.put c (OnlineRun.left a pool ts)) (a' := OnlineRun.left a pool ts) hC re.long rfl rfl).runs c' b hb C' hC' sh' _ _ _ ht'
          · cases List.mem_singleton.1 (List.mem_of_getElem? hb)
            refine ⟨fun n y hy => (nomatch hy), fun k m => ?_⟩
            obtain ⟨z, hz, -⟩ := S.waits c' k m
            exact (lt (by rw [List.length_set]; exact (List.getElem?_eq_some_iff.1 hz).1)).elim
        · exact same B
      · exact same B
  | fastNext c r x =>
    rw [answer_onward]; split
    · rename_i a k ha hk
      obtain ⟨C, hC, S', key, K, ht, sh, -, e, -⟩ := brief_goes T S ha (Up.lookup_mem hk) r 0
      obtain ⟨a₁, h₁, C₁, hC₁, fm, -⟩ := S.waits c k (Up.lookup_mem hk)
      cases ha.symm.trans h₁; cases hC.symm.trans hC₁
      have u := (fine_of T (List.mem_of_getElem? ha) hC).under.1
      obtain ⟨ln, len⟩ := B.runs c a ha C hC fm.1 _ _ _ ht
      have at' : C.at (OnlineRun.on a r).transcript = C.at a.transcript + 1 := u.at_cons r
      rw [e]
      refine Briefed.brief (s := s.onward c a r) ⟨fun c' b hb C' hC' sh' S₁ key₁ K₁ ht' => ?_, B.pads⟩ wide (onward_get ha r) hC ht (u.cons r) sh
        (by rw [at', ← len k (Up.lookup_mem hk)]; rfl) x
      simp only [State.onward, List.getElem?_set] at hb ⊢
      split_ifs at hb with e' e''
      · cases hb; cases hC.symm.trans hC'; cases ht.symm.trans ht'
        refine ⟨fun n y hy => ?_, fun k' m => absurd e'.symm (by simpa using (List.mem_filter.1 m).2)⟩
        obtain ⟨h1, h2⟩ := ln n y hy
        exact ⟨by omega, h2.trans (congrArg (C.briefSent g a.party · key) (Transcript.upto_next (by rw [u.length]; omega)).symm)⟩
      · obtain ⟨h1, h2⟩ := B.runs c' b hb C' hC' sh' _ _ _ ht'
        exact ⟨h1, fun k' m => h2 k' (List.mem_filter.1 m).1⟩
    · exact same B
theorem enter (wide : Bool → X Vals) (e : Entry G) (hC : cs[e.runNo]? = some C) (zero : C.at e.transcript = 0) :
    ∀ r ∈ (fixed g (State.enter (plainHooks wide) e s)).support, Briefed g r.2 cs := by
  intro r hr
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g wide _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  subst hr
  have n : ¬ C.Short (e.run s u).transcript := fun h => by have := h.1.2; change 3 ≤ C.at e.transcript at this; omega
  exact (B.add (s' := s.add (e.run s u)) (a := e.run s u) hC n rfl rfl).ends (add_get ..) hC n _
end Briefed
theorem briefed_carried (hG : G.Ok) : Carried (G := G) g (Briefed g) := ⟨⟨fun _ _ h => (nomatch h), fun _ h => (nomatch h)⟩,
  fun _ _ _ x W B r hr _ => B.answer hG W.tidy W.shorts _ x r hr, fun _ _ e _ B hC h0 r hr _ => B.enter _ e hC h0 r hr,
  fun _ _ _ lt B => ⟨fun c a h C hC => B.runs c a h C (by rwa [List.getElem?_append_left (lt a (List.mem_of_getElem? h))] at hC), B.pads⟩⟩

variable {b : FastPhase G} {j : Party G} {o : OutputShares}
theorem brief_facts {E : Party G → OutputShares} (T : s.Tidy g cs) (S : s.Shorts g cs) (B : Briefed g s cs) (hC : cs[b.no]? = some C) {S' K}
    (ht : b.d.task = .batch S' b.key K) (h : b.Sent s E j) : let d₄ : Transcript G := ⟨b.d.task, b.r₁ :: b.d.past⟩
    let d₅ : Transcript G := ⟨b.d.task, b.r₂ :: b.r₁ :: b.d.past⟩; let d₆ : Transcript G := ⟨b.d.task, b.r₃ :: b.r₂ :: b.r₁ :: b.d.past⟩
    let p := C.pool g b.key; let c := C.c' g d₄ b.key; let l := C.live' g d₄ b.key
    C.Under b.d ∧ C.at b.d = 3 ∧ C.Tries b.d ∧ (∀ x ≠ .wideMask, E j x = Function.update (C.E j) .part (C.term g j) x) ∧ ∃ y₁ y₂ y₃ y₄,
      y₁.1 = sentW p.A (C.ts b.d) (p.on (C.ts b.d)) ∧ y₂.1 = sentGv b.d.task p.maskedKey c (C.ts b.d) l b.r₁.sum ∧
      y₃.1 = sentAcc b.d.task j c l b.r₂.sum ∧ y₄.1 = sentShut b.d.task j c l b.r₂.sum b.r₃.sum ∧ Padded s j (E j) b.d y₁ (b.m₁ j) ∧
      Padded s j (E j) d₄ y₂ (b.m₂ j) ∧ Padded s j (E j) d₅ y₃ (b.m₃ j) ∧ Padded s j (E j) d₆ y₄ (b.m₄ j) ∧
      [b.h₁, b.h₂, b.h₃, b.h₄] = [y₁, y₂, y₃, y₄].map fun y => (y.1.body (b.coordinator E)).sum := by
  intro d₄ d₅ d₆ p c l
  obtain ⟨n, a, k, ha, wt, rfl, own, dg, y₁, y₂, y₃, y₄, lg, p₁, p₂, p₃, p₄, hh⟩ := h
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
  refine ⟨u3, a3, fun _ => ?_, fun x h1 => ?_, y₁, y₂, y₃, y₄, ?_, ?_, ?_, ?_, p₁, p₂, p₃, by rw [show d₆ = a.transcript from dg.symm]; exact p₄, hh⟩
  · rw [Crowd.ts_pre (d' := a.transcript) (e3 ▸ a.transcript.pre_upto _) a3.ge]; exact F.under.2.2 fm.1.1
  · obtain ⟨u, hu⟩ := F.own
    rw [show E a.party = a.own.2 by rw [own], hu, Pi.add_apply, Pi.single_eq_of_ne h1, add_zero, Crowd.owns, if_pos (.inl fm.1.1)]
  · rw [(ln 0 y₁ (by rw [lg]; rfl)).2, e3, Crowd.briefSent, a3]; rfl
  · rw [(ln 1 y₂ (by rw [lg]; rfl)).2, e4, Crowd.briefSent, a4, ct, t4, r4]; rfl
  · rw [(ln 2 y₃ (by rw [lg]; rfl)).2, e5, Crowd.briefSent, a5, ct, r5, ← c5.1, ← c5.2]; rfl
  · rw [(ln 3 y₄ (by rw [lg]; rfl)).2, e6, Crowd.briefSent, a6, ct, r5', r6, ← c6.1, ← c6.2, ← c5.1, ← c5.2]; rfl
theorem sum_padded {E : Party G → OutputShares} {d : Transcript G} (B : Briefed g s cs) (hon : Disjoint d.task.signers G.corrupt) {f : Party G → Outgoing G OutputShares}
    {m : Party G → Vals} (h : ∀ j ∈ d.task.signers, ∃ y, y.1 = f j ∧ Padded s j (E j) d y (m j)) (L : Vals →+ Twin)
    (hL : ∀ j v, L ((f j).shown v) = L v) : L (∑ j ∈ d.task.signers, m j) = L (∑ j ∈ d.task.signers, ((f j).body (additiveShares d.task j (E j))).sum) := by
  cases e : s.fast.pads.lookup d with
  | none => refine congrArg L (sum_congr rfl fun j hj => ?_); obtain ⟨y, -, v, hv, -⟩ := h j hj; rw [e] at hv; cases hv
  | some v =>
    have z := B.pads _ (Up.lookup_mem e)
    rw [sdiff_eq_self_of_disjoint hon] at z
    rw [map_sum, sum_congr rfl fun j hj => show L (m j) = L (((f j).body (additiveShares d.task j (E j))).sum + v j) by
      obtain ⟨y, rfl', v', hv, -, hm⟩ := h j hj
      cases e.symm.trans hv; rw [hm, rfl', hL], ← map_sum, sum_add_distrib, z, add_zero]
theorem place_lt {n a L i : ℕ} (h : a < L) (hi : i < n) : n * a + i < n * L := by nlinarith
def place (k : ℕ) (t : Twin) : Vals →+ Twin := ⟨⟨fun v => t * v k, mul_zero t⟩, fun _ _ => mul_add ..⟩
variable {w : World G} {ds : List (Due G)} {a₀ : PrepRun G} {E : Party G → OutputShares}
theorem brief_tied (hG : G.Ok) (W : Well w g s ds) (B : Briefed g s (w.crowds ds)) {A pick} (H : b.Completed (w, s) A pick a₀ E) :
    ∃ D, Tied w ds b.phase E D ∧ ∀ j ∈ b.d.task.parties, E j .part = (Up.crowdOf w b.no D).term g j := by
  obtain ⟨D, hD, ct, told, hC, ok, -⟩ := ready_due hG W H.toReady
  obtain ⟨-, S, K, ht⟩ := H.task
  obtain ⟨j₀, hj₀⟩ := (keepers_card hG ok ht).2.2.2
  have F (j) (hj : j ∈ b.d.task.signers) := brief_facts W.tidy W.shorts B hC ht (H.sent j hj)
  have own (j) (hj : j ∈ b.d.task.parties) : ∀ x ≠ .wideMask, E j x = Function.update ((Up.crowdOf w b.no D).E j) .part ((Up.crowdOf w b.no D).term g j) x := by
    by_cases k : j ∈ b.d.task.signers
    · exact (F j k).2.2.2.1
    · obtain ⟨c, hc, rfl, e, p⟩ := H.deposited j (mem_sdiff.2 ⟨hj, k⟩)
      obtain ⟨u, hu⟩ := (fine_of W.tidy hc (by rw [e]; exact hC)).own
      intro x hx
      rw [show E c.party = c.own.2 by rw [e], hu, Pi.add_apply, Pi.single_eq_of_ne hx, add_zero, Crowd.owns, if_pos (.inr p)]; rfl
  have F₀ := F j₀ (mem_sdiff.1 hj₀).1
  exact ⟨D, ⟨hD, ct, told, F₀.1, F₀.2.1, F₀.2.2.1, fun j hj x h1 h2 => (own j (mem_sdiff.1 hj).1 x h1).trans (Function.update_of_ne h2 ..)⟩,
    fun j hj => (own j hj .part nofun).trans (Function.update_self ..)⟩
theorem pads_zero (hG : G.Ok) (W : Well w g s ds) {l : Bool} (Gl : Glob g (w, s, l)) {A D'} {v : Phase G} (H : v.Ready (w, s) A a₀) (T : Tied w ds v E D')
    (hon : Disjoint v.d.task.parties G.corrupt) : ∑ j ∈ v.d.task.parties, E j .pad = 0 := by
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
  have od {j} (hj : j ∈ v.d.task.parties) : j ∈ a₀.transcript.task.parties \ G.corrupt := mem_sdiff.2 ⟨Task.holders_subset _ (old ▸ hj), disjoint_left.1 hon hj⟩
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
  rw [← Find.pads_cancel_of (o := w.holds a₀.transcript) (s := v.d.task.parties) (fun i hi j hj _ => keys_swap hG W hc hκ ht (od hi) (od hj)) .online]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ∈ (a₀.transcript.task.parties ∪ a₀.transcript.task.receivers) \ G.corrupt := sdiff_subset_sdiff subset_union_left (Subset.refl _) (od hj)
  obtain ⟨e, he, -, l', u, κ', -, raw, f⟩ := P.seats j (bt ▸ hj')
  obtain ⟨e', he', -, -, -, f'⟩ := passed G _ w hG (planned G hG) W.sane a₀ (List.mem_of_getElem? hc) κ hκ j hj'
  have m : w.peerRun D.base j = w.peerRun a₀.transcript j := Up.mate_of_rid w (by rw [← up, Transcript.rid_upto _ P.long.1]) j
  obtain rfl : e = e' := Option.some.inj ((m ▸ he : w.peerRun a₀.transcript j = some e).symm.trans he')
  obtain ⟨cb, h⟩ := List.getElem?_of_mem (mate_spec he').1
  obtain ⟨-, k, fl⟩ := log_flight W.sane.toTidy h (n := D.base.past.length) (List.getElem?_eq_getElem (by simp; omega))
  have e1 := f {} 0 k _ (u ▸ fl)
  have e2 := f' {} 0 k _ (by rw [len, Nat.add_sub_cancel]; exact fl)
  have kp := mem_union_left a₀.transcript.task.receivers (old ▸ hj)
  rw [if_pos (bt ▸ kp)] at e1; rw [if_pos kp] at e2
  cases e1.symm.trans e2
  have z : (w.committed[v.no]?.elim 0 (·.2 j) : OutputShares) = 0 := by
    cases h : w.committed[v.no]? with
    | none => rfl
    | some y => exact congrFun (Gl.zero y (List.mem_of_getElem? h)) j
  rw [T.own j (mem_sdiff.2 ⟨hj, disjoint_left.1 hon hj⟩) .pad nofun nofun]
  show fill D.base.afterCommit.task j _ (D.raw j + w.committed[v.no]?.elim 0 (·.2 j)) _ = _
  rw [T.task, hv, z, add_zero, ← raw]
  simp only [fill, Function.update_of_ne (show Output.pad ≠ .key from nofun), Pi.add_apply, zero, Pi.single_eq_same, zero_add, World.holds,
    Option.mem_def.1 he', Option.elim, Task.padSet, bt, show a₀.transcript.task.receivers = ∅ by rw [ht]; rfl, notMem_empty, if_false, ← old, hv]
theorem shut_congr (t : Task G) (c : ℕ → Option Shared.Gauss.Chal) (l : List ℕ) {y y' : Vals} {τ : ℕ}
    (h : (MacField.element y (l.idxOf τ)).1 = (MacField.element y' (l.idxOf τ)).1) (o : OutputShares) (k : ℕ) :
    (fieldShut t c l y o τ k).1 = (fieldShut t c l y' o τ k).1 := by
  simp only [fieldShut, macTimes, MacField.byCoef, cut, Pi.add_apply, Prod.fst_add, Prod.fst_mul, h]
theorem brief_signs (hG : G.Ok) (W : Well w g s ds) (B : Briefed g s (w.crowds ds)) {l₀ : Bool} (Gl : Glob g (w, s, l₀)) (whole : ¬ s.BrokenAt g)
    (H : b.Completed (w, s) (g (.a b.key.rho)) (picksAt g b.phase) a₀ E) {p wt} {ok : Prop} (hp : picksAt g b.phase b.τ = some p)
    (hw : b.phase.digits (g (.a b.key.rho)) b.τ = some wt) (tk : b.τ ∈ b.phase.taken (picksAt g b.phase))
    (acc : Accepted g (b.key.pk (g (.a b.key.rho))) b.phase.msg (assemble (b.key.pk (g (.a b.key.rho))) wt p (b.phase.z (picksAt g b.phase) p)) → ok) :
    b.phase.Signs (w, s) (g (.a b.key.rho)) a₀ E p (assemble (b.key.pk (g (.a b.key.rho))) wt p (b.phase.z (picksAt g b.phase) p)) ok := by
  obtain ⟨D, T, part⟩ := brief_tied hG W B H
  obtain ⟨k, ck, wh, c0, hc⟩ := T.key hG W H.toReady Gl.single whole
  have pad : ∑ j ∈ b.d.task.parties, E j .pad = 0 := pads_zero hG W Gl H.toReady T H.honest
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
  have hon (j) (hj : j ∈ b.d.task.parties) : j ∈ b.d.task.parties \ G.corrupt := mem_sdiff.2 ⟨hj, disjoint_left.1 H.honest hj⟩
  have honK : Disjoint b.d.task.signers G.corrupt := H.honest.mono_left (Task.keepers_old _)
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
  let d₄ : Transcript G := ⟨b.d.task, b.r₁ :: b.d.past⟩
  have F (j) (hj : j ∈ b.d.task.signers) := (brief_facts W.tidy W.shorts B hC ht (H.sent j hj)).2.2.2.2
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
  replace hj₀ := (mem_sdiff.1 hj₀).1
  have term' (j) (hj : j ∈ b.d.task.parties) : E j .part = depositShare b.d.task j (C.pool g b.key) (E j) := by
    rw [part j hj, Gap.term_alike _ _ _ fun x h1 h2 => own j (hon j hj) x h2 h1]
    unfold Crowd.term; rw [ct, ht]
  have rep (F : Party G → OutputShares → Vals) : replied b.d.task (C.pool g b.key) E j₀ F =
      ∑ i ∈ b.d.task.signers, F i (additiveShares b.d.task i (E i)) + F j₀ (b.coordinator E) := by
    have e : hubKeep b.d.task (C.pool g b.key) E = b.coordinator E := funext fun x => by
      rw [hubKeep, FastPhase.coordinator, hold, sum_congr rfl fun j hj => term' j (mem_sdiff.1 hj).1]
    rw [replied, e]
    refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
    rw [keeperKeep, ← term' i (Task.keepers_old _ hi), Function.update_eq_self]
  obtain ⟨h1, h2, -, h4⟩ := complete G b.d.task (C.pool g b.key) c' E (C.ts b.d) (C.c' g d₄ b.key) j₀ hG ok'
    ⟨_, _, _, ht, by rw [ht] at k0; exact k0⟩
    (fun τ hτ => ct ▸ cr.2.2.2.2 τ (Option.isSome_iff_ne_none.2 ((tries ⟨by rw [ct, ht], at3.ge⟩).2.2 τ hτ)))
    (fun j hj x hx => (on j (hon j (hold ▸ hj)) x hx).trans (by simp [curve, Finset.sum_apply])) (hold ▸ pad)
  simp only [rep] at h1 h4
  set l := (C.ts b.d).filter (C.c' g d₄ b.key · ≠ none)
  obtain ⟨y₁, y₂, y₃, y₄, e₁, e₂, e₃, e₄, -, -, -, -, hh⟩ := F j₀ hj₀
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, e₁, e₂, e₃, e₄] at hh
  rw [show C.live' g ⟨b.d.task, b.r₁ :: b.d.past⟩ b.key = l from live', show C.c' g ⟨b.d.task, b.r₁ :: b.d.past⟩ b.key = C.c' g d₄ b.key from rfl] at hh
  have full {d : Transcript G} (hd : d.task = b.d.task) {l' n x st} {m : Party G → Vals} (h : ∀ j ∈ d.task.signers, ∃ y, y.1 = briefSent l' n x st (fun _ => False) (fun _ => True) ∧
      Padded s j (E j) d y (m j)) : ∑ j ∈ b.d.task.signers, m j =
      ∑ j ∈ b.d.task.signers, ((briefSent (G := G) l' n x st (fun _ => False) fun _ => True).body (additiveShares b.d.task j (E j))).sum := by
    funext i
    have at' (t : Twin) (hL) := sum_padded B (hd ▸ honK) h (place i t) hL
    rw [hd] at at' h
    have out (j) (hj : j ∈ b.d.task.signers) : (¬ i < n.1 * l'.length → (m j i).1 = 0) ∧ (¬ i < n.2 * l'.length → (m j i).2 = 0) := by
      obtain ⟨y, e, v, -, -, hm⟩ := h j hj
      rw [hm, e]; exact ⟨fun h => if_neg h, fun h => if_neg h⟩
    refine Prod.ext ?_ ?_
    · by_cases lt : i < n.1 * l'.length
      · have := congrArg Prod.fst (at' (1, 0) fun j v => by simp [place, briefSent, cut, lt, Prod.ext_iff])
        simpa only [place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_mul, one_mul] using this
      · simp only [Finset.sum_apply, Prod.fst_sum]
        exact sum_congr rfl fun j hj => ((out j hj).1 lt).trans (if_neg lt).symm
    · by_cases lt : i < n.2 * l'.length
      · have := congrArg Prod.snd (at' (0, 1) fun j v => by simp [place, briefSent, cut, lt, Prod.ext_iff])
        simpa only [place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_mul, one_mul] using this
      · simp only [Finset.sum_apply, Prod.snd_sum]
        exact sum_congr rfl fun j hj => ((out j hj).2 lt).trans (if_neg lt).symm
  have ew := H.sums.1.trans (congrArg₂ (· + ·) (full rfl fun j hj => let ⟨y, _, _, _, e, _, _, _, p, _⟩ := F j hj; ⟨y, e, p⟩) hh.1)
  have ex := H.sums.2.1.trans (congrArg₂ (· + ·) (full (d := d₄) rfl fun j hj =>
    let ⟨_, y, _, _, _, e, _, _, _, p, _⟩ := F j hj; ⟨y, live' ▸ e, p⟩) hh.2.1)
  change b.r₁.sum = ∑ i ∈ b.d.task.signers, ((sentW (G := G) (C.pool g b.key).A (C.ts b.d) ((C.pool g b.key).on (C.ts b.d))).body (additiveShares b.d.task i (E i))).sum + _ at ew
  change b.r₂.sum = ∑ i ∈ b.d.task.signers, ((sentGv b.d.task (C.pool g b.key).maskedKey (C.c' g d₄ b.key) (C.ts b.d) l b.r₁.sum).body (additiveShares b.d.task i (E i))).sum + _ at ex
  simp only [← ew] at h1 h4
  simp only [← ex] at h4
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
    have lt : 1280 * l.idxOf b.τ + i.val < 1280 * l.length := place_lt idx i.2
    have ey : (MacField.element b.r₃.sum (l.idxOf b.τ)).1 = (MacField.element (∑ i ∈ b.d.task.signers, ((sentAcc b.d.task i (C.c' g d₄ b.key) l b.r₂.sum).body
        (additiveShares b.d.task i (E i))).sum + ((sentAcc b.d.task j₀ (C.c' g d₄ b.key) l b.r₂.sum).body (b.coordinator E)).sum) (l.idxOf b.τ)).1 := by
      refine congrArg ofCoords (funext fun a => ?_)
      have la : 4 * l.idxOf b.τ + a.val < 4 * l.length := place_lt idx a.2
      have := congrArg Prod.fst (sum_padded (d := ⟨b.d.task, b.r₂ :: b.r₁ :: b.d.past⟩) B honK (f := fun i => sentAcc b.d.task i (C.c' g d₄ b.key) l b.r₂.sum)
        (fun j hj => let ⟨_, _, y, _, _, _, e, _, _, _, p, _⟩ := F j hj; ⟨y, live' ▸ e, p⟩) (place (4 * l.idxOf b.τ + a) (1, 0))
        fun j v => by simp [place, sentAcc, briefSent, cut, la, Prod.ext_iff])
      simp only [place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_mul, one_mul] at this
      show (b.r₃.sum (4 * l.idxOf b.τ + a)).1 = _
      rw [H.sums.2.2, hh.2.2.1, Pi.add_apply, Prod.fst_add, this]; rfl
    have := congrArg Prod.fst (sum_padded (d := ⟨b.d.task, b.r₃ :: b.r₂ :: b.r₁ :: b.d.past⟩) B honK
      (f := fun i => sentShut b.d.task i (C.c' g d₄ b.key) l b.r₂.sum b.r₃.sum)
      (fun j hj => let ⟨_, _, _, y, _, _, _, e, _, _, _, p, _⟩ := F j hj; ⟨y, live' ▸ e, p⟩) (place (1280 * l.idxOf b.τ + i) (1, 0))
      fun j v => by simp [place, sentShut, briefSent, cut, lt, Prod.ext_iff])
    simp only [place, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_mul, one_mul] at this
    refine congrArg (fun x : Moulin.Fp => ((x.val : ℕ) : Fq)) ?_
    rw [Pi.add_apply, Prod.fst_add, this, hh.2.2.2]
    simp only [sentShut, briefSent, Pi.add_apply, Prod.fst_add, Finset.sum_apply, Prod.fst_sum, cut, if_pos lt,
      byTry_at _ (idxOf?_get mem).2 (show i.val < 1280 from i.2), shut_congr _ _ _ ey]
theorem sums : Sums := fun G A hG => by
  constructor
  · refine (chance_le hG _ A true fun g b z hz kept whole => by_contra fun h => ?_).trans_eq (by simp only [if_true]; ring)
    obtain ⟨p, wt, ok, hp, hw, tk, acc, a, o, H, bad⟩ := fails_spec h
    obtain ⟨ds, W, B, -⟩ := inv hG (briefed_carried hG) hz kept
    exact bad (brief_signs hG W B (glob hG (planned G hG) hz) (whole rfl) H hp hw tk acc)
  · refine (chance_le hG _ A false fun g b z hz kept _ => by_contra fun h => ?_).trans_eq (by simp)
    obtain ⟨p, wt, ok, hp, hw, tk, acc, a, o, H, bad⟩ := fails_spec h
    obtain ⟨ds, W, B, N⟩ := inv hG (briefed_carried hG) hz kept
    obtain ⟨D, T, -⟩ := brief_tied hG W B H
    exact bad (lifts_of hG W T (glob hG (planned G hG) hz) kept N H.toReady (List.mem_filter.1 (List.mem_filter.1 tk).1).1)
end MoulinHelped.Correct
