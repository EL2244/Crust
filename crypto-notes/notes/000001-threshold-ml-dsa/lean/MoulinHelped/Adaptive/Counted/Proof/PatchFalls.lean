import MoulinHelped.Adaptive.Counted.Proof.BankSpoke
import MoulinHelped.Adaptive.Counted.Proof.PatchPlan
/-! # A fall: the test, the patches, the history and the state without the party -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

section
variable {Q α γ : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val} {r : Cost.Rep α} {c c' c'' : Code} {b n n' n'' : ℕ}
theorem ex_leaves {p : Prog Q R α} {T : α → Prop} (h : Cost.Ex E δ J v p r c n) (h' : Leaves T p) :
    Cost.Ex E δ J v p (fun a w => r a w ∧ T a) c n := by
  have key {γ : Type} {P : α → γ → ℕ → Prop} {p m} (h : Sim δ J P p m) : Leaves T p → Sim δ J (fun a y g => P a y g ∧ T a) p m := by
    induction h with
    | ret h => exact fun l => .ret ⟨h, l⟩
    | ask hc _ ih => exact fun l => .ask hc fun r w hr => ih r w hr (l r)
    | draw C b hC _ ih => exact fun l => .draw C b hC fun z hz => ih z hz (l _)
    | alike h h' _ ih => exact fun l => .alike h h' (ih (h.2.leaves l))
  exact ⟨(key h.out h').mono fun _ _ _ g => ⟨⟨g.1.1, g.2⟩, g.1.2⟩⟩
theorem ex_eq {p p' : Prog Q R α} (h : Cost.Ex E δ J v p r c n) (e : p' = p) : Cost.Ex E δ J v p' r c n := e ▸ h
/-- A test, where each branch pays its own steps. -/
theorem ex_either {P : Prop} {p p' : Prog Q R α} (h : Ev E v P (sized b) c n) (h' : P → Cost.Ex E δ J v p r c' n')
    (h'' : ¬ P → Cost.Ex E δ J v p' r c'' n'') : Cost.Ex E δ J v (if P then p else p') r (.ite c c' c'') (n + (if P then n' else n'') + 1) :=
  ⟨Sim.test h (fun m hm e => by rw [if_pos e, if_pos e]; exact (h' e).out.mono fun a y g ⟨h1, h2⟩ => ⟨h1, by simp only; omega⟩)
    fun m hm e => by rw [if_neg e, if_neg e]; exact (h'' e).out.mono fun a y g ⟨h1, h2⟩ => ⟨h1, by simp only; omega⟩⟩
/-- A fold, where each item x pays φ x. -/
theorem ex_foldSum {f : γ → α → Prog Q R γ} {s : γ} {l : List α} (φ : α → ℕ) (I : Cost.Rep γ) (h : Ev E v l (many r b) c n)
    (h' : Ev E v s I c' n') (step : ∀ x ∈ l, ∀ y w u, I y w → r x u → Cost.Ex E δ J (pair (pair v w) u) (f y x) I c'' (φ x)) :
    Cost.Ex E δ J v (l.foldlM f s) I (foldCode c c' c'') (n + n' + (l.map fun x => φ x + b.size + 23).sum + 16) := by
  obtain ⟨x, y, m, e₁, h1, h4, h5⟩ := evTwice h h'
  refine ⟨?_⟩
  rw [foldlM_rounds, run, run, run, run, e₁]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (again _ x.rounds (pair v (pair x y))) _) _)
  rw [h1.2.1]
  refine ((Sim.again (r' := fun s w => I s w.snd.snd) (left := fun _ s => (s.1.map fun x => φ x + b.size + 23).sum + 1)
    (S := fun i s w => s.1 ⊆ l ∧ s.1.length = i ∧ w.fst = v ∧ many r b s.1 w.snd.fst ∧ I s.2 w.snd.snd)
    (fun s w h => ⟨h.2.2.2.2, by omega⟩) ?_ _ _ _ ⟨List.Subset.refl _, rfl, rfl, h1, h4⟩).right' _).right _ ?_
  · rintro i ⟨_ | ⟨a, l'⟩, s⟩ w ⟨g1, g2, rfl, g4, g5⟩
    · cases g2
    obtain ⟨u, t, e, g6, g7⟩ := g4.split
    have := step a (g1 (by simp)) s _ w.snd.fst.fst g5 (by rw [e]; exact g6)
    refine ((((this.out.maps (fun s => Sum.inl (l', s)) _).right' _).right' _).right' _).mono ?_
    rintro _ _ g ⟨_, ⟨_, ⟨_, ⟨s', z, ⟨k1, k2⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have := Nat.size_le_size (g2.ge.trans g4.1)
    exact ⟨by simp [Val.fst], ⟨fun _ e => g1 (List.mem_cons_of_mem _ e), by simpa using g2, rfl,
      by change many r b l' w.snd.fst.snd; rw [e]; exact g7, k1⟩, by simp only [Nat.size_one, List.map_cons, List.sum_cons]; omega⟩
  · rintro s _ g ⟨z, ⟨k1, k2⟩, rfl⟩
    exact ⟨k1, by simp only at *; omega⟩
end

section
variable {z z' : Stand G} {j : Party G}
theorem may_iff (h : G.Bears z.fallen) : z.May j ↔ ¬ j ∈ z.fallen ∧ #(G.members (G.committee j) ∩ z.fallen) < G.f (G.committee j) := by
  refine and_congr_right fun e => ?_
  have own : #(G.members (G.committee j) ∩ insert j z.fallen) = #(G.members (G.committee j) ∩ z.fallen) + 1 := by
    rw [inter_insert_of_mem (by simp [Setup.members]), card_insert_of_notMem fun g => e (mem_inter.1 g).2]
  refine ⟨fun g => Nat.lt_of_succ_le (own.symm.trans_le (g _)), fun g ρ => ?_⟩
  by_cases q : G.committee j = ρ
  · subst q; exact own.trans_le g
  · rw [inter_insert_of_notMem (by simpa [Setup.members] using q)]; exact h ρ
theorem begun_framed (h : Stored.Framed z z') : Stored.begun z' = Stored.begun z := by
  have := congrArg (List.map fun y : Party G × Transcript G × _ => (y.1, y.2.1.task)) h.early
  rwa [List.map_map, List.map_map] at this
theorem shows_framed (h : Stored.Framed z z') : shows z' j = shows z j := by
  have e₁ := congrArg (List.countP fun I : SessionId G => j ∈ seats I.1) h.keys
  have e₂ := congrArg (List.countP fun y : Party G × _ => y.1 = j) h.early
  have e₃ := congrArg (List.countP fun y : Party G × _ => y.1 = j) h.late
  simp only [List.countP_map] at e₁ e₂ e₃
  rw [shows, shows, h.stored, h.linked, h.marks]
  exact congrArg (· + _ + _ + _) (congrArg₂ _ (congrArg₂ _ e₁ e₂) e₃)
end
theorem may_made : Made (2 ^ 8) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) wz, z.Tidy → stand β n z wz →
    Ev E (pair (code j) wz) (z.May j) (sized 2) c (2 ^ 11 + 4 * π) :=
  ⟨_, fun E β π _ n z j wz ht hz => by
    have : Has seat j (code j) := ⟨rfl, seat_size j⟩
    have g₀ := stand_flags (E := E) (v := pair (code j) wz) (ev_snd hz)
    have g₁ : Ev E (pair (code j) wz) _ (upto 64) _ _ := table.get (f := fun ρ : ℕ => #(G.members ρ ∩ z.fallen))
      ((ev_snd hz).place 2 fun _ u => u.2.2.1) (x := G.committee j) (b := 257) inferInstance
    have g₂ : Ev E (pair (code j) wz) #(G.members (G.committee j) ∩ z.fallen) (sized 8) _ _ := g₁.as fun _ u => sized_le (by decide +kernel) (upto_sized u)
    have g₃ : Ev E (pair (code j) wz) (G.f (G.committee j)) (upto 63) _ _ := inferInstance
    have g₄ : Ev E (pair (code j) wz) (G.f (G.committee j)) (sized 7) _ _ := g₃.as fun _ u => sized_le (by decide +kernel) (upto_sized u)
    exact (Ev.test inferInstance (may_iff ht.bears).symm).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem due_made : Made (2 ^ 8) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) wz l, n < 2 ^ 299 → stand β n z wz →
    Stored.due z.w.committed (G.committee j) = l → l.length < 2 ^ 299 ∧ Ev E (pair (code j) wz) l (many (Cost.both cnt rid) l.length) c (2 ^ 10 + π + l.length * 327) :=
  ⟨_, fun E β π _ n z j wz l hn hz e => by
    have : Has seat j (code j) := ⟨rfl, seat_size j⟩
    let _ := Bad.of z.fallen
    have g₀ : Ev E (pair (code j) wz) z.w (world β n) _ _ := stand_world (ev_snd hz)
    have g₁ : Ev E (pair (code j) wz) z.w.committed passes _ _ := inferInstance
    have g₂ : Ev E (pair (code j) wz) l.reverse (many (Cost.both cnt rid) z.w.committed.length) _ _ := e ▸
      table.get (f := fun ρ => (Stored.due z.w.committed ρ).reverse) (g₁.place 3 fun _ u => u.2.2.2.1) (x := G.committee j) (b := 257) inferInstance
    have lt : l.length < 2 ^ 299 := (List.length_reverse (as := l) ▸ g₂.long.trans hz.1.1.2.2).trans_lt hn
    have g₃ := g₂.fewer (List.length_reverse (as := l)).le
    have g₄ : Ev E (pair (code j) wz) l.reverse.reverse _ _ _ := inferInstance
    have := Nat.mul_le_mul_left l.length (show 5 + l.length.size + 23 ≤ 327 by have := Nat.size_le.2 lt; omega)
    exact ⟨lt, (List.reverse_reverse l ▸ g₄).le (by omega)⟩, Sized.out.trans (by decide +kernel)⟩
theorem linked_made (G : Setup) : Made (2 ^ 8) fun c => ∀ E β [Fair G] n (z : Stand G) (j : Party G) wz l, n < 2 ^ 299 → Few n z → stand β n z wz →
    Stored.linked z.links j = l → l.length < 2 ^ 299 ∧ Ev E (pair (code j) wz) l (many (digest β) l.length) c (2 ^ 10 + l.length * 327) :=
  ⟨_, fun E β _ n z j wz l hn few hz e => by
    have g₂ : Ev E (pair (code j) wz) l.reverse (many (digest β) z.links.length) _ _ := e ▸
      table.get (f := fun i => (Stored.linked z.links i).reverse) ((stand_links (ev_snd hz)).comp (c' := .snd) fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩)
        (⟨_, _, rfl, ⟨rfl, seat_size j⟩, le_rfl⟩ : Ev E (pair (code j) wz) j seat .fst 1)
    have lt : l.length < 2 ^ 299 := (List.length_reverse (as := l) ▸ g₂.long.trans few.2.2.1).trans_lt hn
    have g₃ := g₂.fewer (List.length_reverse (as := l)).le
    have g₄ : Ev E (pair (code j) wz) l.reverse.reverse _ _ _ := inferInstance
    have := Nat.mul_le_mul_left l.length (show 5 + l.length.size + 23 ≤ 327 by have := Nat.size_le.2 lt; omega)
    exact ⟨lt, (List.reverse_reverse l ▸ g₄).le (by omega)⟩, Sized.out.trans (by decide +kernel)⟩
theorem falls (hP : Patches k) (hR : PatchRounds k) (hH : History k) (hW : Without k) : Falls k := by
  obtain ⟨cP, hP, sP⟩ := hP; obtain ⟨cR, hR, sR⟩ := hR; obtain ⟨cH, hH, sH⟩ := hH; obtain ⟨cW, hW, sW⟩ := hW
  have : Sized cP (2 ^ 28) := ⟨sP⟩; have : Sized cR (2 ^ 25) := ⟨sR⟩; have : Sized cH (2 ^ 20) := ⟨sH⟩; have : Sized cW (2 ^ 20) := ⟨sW⟩
  exact ⟨_, fun E β π _ δ φ n ⟨z, m⟩ j wz hn ht few hz => by
    have use {α : Type} {x : α} {r c a} (h : Ev E (pair (code j) wz.fst) x r c a) : Ev E (pair (code j) wz) x r (.comp c (.pair .fst (.comp .fst .snd))) (a + 5 + 1) :=
      evAfter h rfl
    obtain ⟨lt, g₀⟩ := (due_made k).spec E β π n z j _ _ hn hz.1 rfl
    obtain ⟨lt', g₁⟩ := (linked_made G).spec E β n z j _ _ hn few hz.1 rfl
    let I : Cost.Rep (Stand G) := fun y w => stand β n y w ∧ y.Tidy ∧ Stored.Framed z y
    let I' : Cost.Rep (Stand G × Stored.Side G) := fun y w => standing β n y w ∧ y.1.Tidy ∧ Stored.Framed z y.1 ∧ y.2.spoke = m.spoke
    have g₂ (may : z.May j) := ex_foldSum (δ := δ) (J := notePort β φ) (f := Stored.patch j m.extra)
      (fun x => patchFee π φ + visits z j x * handFee π + 26) I (use g₀) (use (ev_snd ⟨hz.1, ht, .refl z⟩)) fun x e y w u p q => (ex_leaves
      ((hP E β π δ φ n y j x _ _ _ _ hn p.2.1 (p.2.2.may.2 may) p.1 hz.2.2.1 hz.2.2.2.2 q (p.2.2.committed ▸ e)).after (k := 25)
        (c' := .pair (.comp .fst (.comp .fst .fst)) (three (.comp .snd .fst) .snd (.comp (placeCode 1) (.comp .snd (.comp .snd (.comp .fst .fst)))))) rfl)
      (Stored.patch_kept _ p.2.1 x)).mono (fun _ _ g => ⟨g.1, g.2.1, p.2.2.trans g.2.2⟩) (by rewrite [p.2.2.visits]; exact (Nat.add_assoc _ 25 1).le)
    have g₃ (y : Held I) := ex_foldSum (δ := δ) (J := notePort β φ) (f := Stored.patchRound j) (s := (y.a, m))
      (fun d => padFee π + (if Stored.Closes j (z, m) d then shutFee π φ else 0) + 16) I'
      ((use g₁).inRound (s := y.w)) (c' := .pair .snd (.comp .snd (.comp .snd .fst))) (n' := 7)
      ⟨pair y.w wz.snd, 7, rfl, ⟨⟨y.ok.1, hz.2⟩, y.ok.2.1, y.ok.2.2, rfl⟩, le_rfl⟩ fun d e x w u p q => (ex_leaves
      ((hR E β π δ φ n x j d _ _ hn p.1 q (p.2.2.1.linked ▸ e)).after (k := 15)
        (c' := three (.comp .fst (.comp .fst (.comp .fst .fst))) (.comp .snd .fst) .snd) rfl)
      ((Stored.patchRound_kept p.2.1 d).and (Stored.patchRound_spoke x d))).mono
        (fun _ _ g => ⟨g.1, g.2.1.1, p.2.2.1.trans g.2.1.2, g.2.2.trans p.2.2.2⟩) (by rewrite [show Stored.Closes j x d = _ from propext (p.2.2.1.closes p.2.2.2 d)]; exact (Nat.add_assoc _ 15 1).le)
    let own : Code := .pair (.comp .fst (.comp .fst .fst)) (.comp .fst .snd)
    have g₄ (may : z.May j) (u) (y : Held I') : Ev E (pair (pair (pair (code j) wz) u) y.w)
        (Counted.Call.shown (Stored.begun z) (.fall j) (some (y.a.1.history j)), y.a.1.without j, y.a.2)
        (Cost.both (shownIn (replyBits β n)) (standing β n)) (.pair (.comp cH own) (.pair (.comp cW own) (.comp .snd .snd)))
        ((shows z j + 1) * (21 * 2 ^ 40 + 2 ^ 9 * π) + 9 + 1 + ((shows z j + 1) * (2 ^ 42 + 2 ^ 17 * π) + 9 + 1 + 3 + 1) + 1) := by
      have use {α : Type} {x : α} {r c a} (h : Ev E (pair (code j) y.w.fst) x r c a) : Ev E (pair (pair (pair (code j) wz) u) y.w) x r
        (.comp c own) (a + 9 + 1) := evAfter h rfl
      have H := use (hH E β π n y.a.1 j _ hn y.ok.2.1 (y.ok.2.2.1.few few) y.ok.1.1)
      have W := use (hW E β π n y.a.1 j _ hn y.ok.2.1 (y.ok.2.2.1.may.2 may) y.ok.1.1)
      have S : Ev E (pair (pair (pair (code j) wz) u) y.w) y.a.2 (aside β) (.comp .snd .snd) 3 := ⟨_, _, rfl, y.ok.1.2, le_rfl⟩
      rw [shows_framed y.ok.2.2.1] at H W; rw [begun_framed y.ok.2.2.1] at H
      exact (H.two (W.two S)).as (by rintro _ ⟨_, _, rfl, p, _, _, rfl, p'⟩; exact ⟨p, p'⟩)
    rw [Stored.answer, apply_ite (Functor.map _)]
    simp only [_root_.map_bind, map_pure]
    refine Cost.Ex.mono (r := Cost.both (shownIn (replyBits β n)) (standing β n)) (ex_either (use ((may_made k).spec E β π n z j _ ht hz.1)) (fun may => Ex.bind (f := fun _ => Cost.both (shownIn (replyBits β n)) (standing β n))
      (h := g₂ may) (h' := fun y => Ex.bind (f := fun _ => Cost.both (shownIn (replyBits β n)) (standing β n))
        (h := ex_eq (p' := (Stored.linked y.a.links j).foldlM _ _) (g₃ y) (by rw [y.ok.2.2.linked])) (h' := fun x => Ex.pure (h := g₄ may _ x))))
      fun _ => Ex.pure (h := ((evEnd.two (ev_snd hz)).as (by
        rintro _ ⟨_, _, rfl, rfl, p⟩; exact ⟨⟨rfl, Nat.succ_le_of_lt (by unfold replyBits; positivity)⟩, p⟩)))) (fun _ _ => id) ?_
    unfold owed showFee; dsimp only
    split_ifs
    · generalize Stored.due z.w.committed (G.committee j) = l at *
      generalize Stored.linked z.links j = l' at *
      have := Nat.size_le.2 lt; have := Nat.size_le.2 lt'
      have e := List.sum_le_sum (l := l) (f := fun x => patchFee π φ + visits z j x * handFee π + 26 + l.length.size + 23 + 327)
        (g := fun x => patchFee π φ + 2 ^ 10 + visits z j x * handFee π) fun _ _ => by omega
      have e' := List.sum_le_sum (l := l') (f := fun d => padFee π + (if Stored.Closes j (z, m) d then shutFee π φ else 0) + 16 + l'.length.size + 23 + 327)
        (g := fun d => padFee π + 2 ^ 10 + if Stored.Closes j (z, m) d then shutFee π φ else 0) fun _ _ => by omega
      rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul] at e e'
      simp only [Nat.mul_add (_ + 1), Nat.mul_add (shows z j), Nat.succ_mul, Nat.mul_left_comm (shows z j) _ π]
      omega
    · omega, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
