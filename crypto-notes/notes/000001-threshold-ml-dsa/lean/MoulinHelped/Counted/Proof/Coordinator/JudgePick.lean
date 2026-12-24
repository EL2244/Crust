import Moulin.Counted.IntVec
import MoulinHelped.Counted.Proof.Coordinator.JudgeTrial
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Cheaters.Judge
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n N ρ ψ i β π : ℕ} {z : ℕ → Search G}
variable {l : List (Finset (Party G))} {S U out : Finset (Party G)} {p : Selector G}

def Turns (ρ : ℕ) (p : Selector G) : Prop :=
  p.suspects ≠ [] ∧ min (G.f ρ : ℤ) (places G ρ) / 2 < #p.marked + (apart (among p.disputes p.marked)).length
theorem prep_eq : p.prep ρ = ⟨p.blamed, p.queue, if Turns ρ p then [] else p.suspects, p.disputes, p.matched,
    decide ((Turns ρ p ∨ p.wide = true) ∧ 2 * p.blamed.length < G.f ρ), p.stuck, p.failed, p.allowed⟩ := by
  unfold Selector.prep
  by_cases e : Turns ρ p
  · rw [if_pos (show p.suspects ≠ [] ∧ _ from e)]; simp [e]
  · rw [if_neg (show ¬ (p.suspects ≠ [] ∧ _) from e)]; simp [e]
theorem Neat.prep (h : Neat ρ p) : Neat ρ (p.prep ρ) := by
  rw [prep_eq]; refine ⟨h.named, h.queue, ?_, h.pairs, h.matched, h.allowed⟩
  dsimp only; split_ifs; exacts [by simp, h.suspects]
theorem prep_made : Made 4000 fun g => ∀ (G : Setup) [Fair G] E ρ (p : Selector G) u t w, home (G.f ρ) u → sized (2 ^ 16 + 8) (places G ρ) t →
    planner ρ p w → Ev E (pair (pair u t) w) (p.prep ρ) (planner ρ) g (2 ^ 32) :=
  ⟨_, fun G _ E ρ p u t w h₁ h₂ h₃ => by
    have : Has home (G.f ρ) u := ⟨h₁⟩; have : Has _ (places G ρ) t := ⟨h₂⟩; have : Has (planner ρ) p w := ⟨h₃⟩
    have n := h₃.neat
    have e : p.marked ⊆ G.members ρ := fun j q => by
      simp only [Selector.marked, List.mem_toFinset, List.mem_append] at q
      rcases q with (q | q) | q; exacts [n.named.2 j q, n.queue.2 j q, n.suspects.2 j q]
    have g₁ : Ev E (pair (pair u t) w) (Turns ρ p) (sized 2) _ _ := ((inferInstance : Ev E (pair (pair u t) w) (p.blamed ++ p.queue ++ p.suspects)
        (many seat _) _ _).toParties ((on_card e).trans (by decide))).keep fun s q =>
      have : Has seatSet p.marked s := ⟨q⟩
      have := ev_apart (Ev.want : Ev E (pair (pair (pair u t) w) s) (among p.disputes p.marked) _ _ _) n.pairs.2.among
      (Ev.want : Ev E (pair (pair (pair u t) w) s) (p.suspects ≠ [] ∧ min (G.f ρ : ℤ) (places G ρ) / 2 <
        #p.marked + (apart (among p.disputes p.marked)).length) (sized 2) _ _)
    have n' := n.prep
    rw [prep_eq] at n' ⊢
    have g := g₁.keep fun s q =>
      have : Has (sized 2) (Turns ρ p) s := ⟨q⟩
      ev_plan (E := E) (v := pair (pair (pair u t) w) s) (n₁ := 128) (n₂ := 128) (n₃ := max 0 128) (n₄ := 2 ^ 13) (n₅ := 64) n'
        (by dsimp only; exact Ev.want)
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

def pickEnd (ρ : ℕ) (q : Selector G) (y : Option (List (Finset (Party G)) × List (Party G))) : Selector G × Option (List (Party G)) :=
  (y.filter fun _ => ¬ q.stuck).elim (q, none) fun y => ({ q with matched := y.1, allowed := y.2 }, some (if q.wide then y.2 else y.2.take (G.minBatch ρ)))
theorem ends_made : Made 1000 fun g => ∀ (G : Setup) [Fair G] E ρ (q : Selector G) out y u t w, home (G.minBatch ρ) u → planner ρ q t →
    maybe tried y w → (∀ x ∈ y, Sound ρ out x) → (q.blamed ++ q.suspects).toFinset ⊆ out →
    Ev E (pair (pair u t) w) (pickEnd ρ q y) (picking ρ) g (2 ^ 26) :=
  ⟨_, fun G _ E ρ q out y u t w h₁ h₂ h₃ e e' => by
    have : Has home (G.minBatch ρ) u := ⟨h₁⟩; have : Has (planner ρ) q t := ⟨h₂⟩
    have n := h₂.neat
    have g₀ {v c m} (h : Ev E v q (planner ρ) c m) : Ev E v (q, none) (picking ρ) (.pair c (.num 0)) (m + 1 + 1) :=
      (h.two (evNone (r := picked ρ q))).as fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨fun _ => p, p'⟩
    have g := Ev.caseOption (r := fun x s => tried x s ∧ Sound ρ out x) (r' := picking ρ) (pickEnd ρ q)
      (ev_snd (E := E) (v := pair u t) (x := y) (w := w) (by cases y; exacts [h₃, ⟨h₃.1, h₃.2, e _ rfl⟩])) (g₀ Ev.want) fun x =>
      have : Has tried x.a x.w := ⟨x.ok.1⟩
      have s := x.ok.2
      have all := fun j g => (s.2.2.2 j g).1
      have : Ev E (pair (pair (pair u t) w) x.w) x.a.2 (many seat 128) _ _ :=
        (Ev.want : Ev E _ x.a.2 (many seat 256) _ _).as fun _ p => p.le (on_length all (s.2.1.imp ne_of_lt))
      have h₄ := ev_plan (E := E) (v := pair (pair (pair u t) w) x.w) (p := { q with matched := x.a.1, allowed := x.a.2 }) (n₁ := 128) (n₂ := 128) (n₃ := 128)
        (n₄ := 2 ^ 13) (n₅ := 128) ⟨n.named, n.queue, n.suspects, n.pairs, s.1, s.2.1, all⟩ (by dsimp only; exact Ev.want)
      have h₅ := (Ev.into' (inferInstance : Ev E (pair (pair (pair u t) w) x.w) (some (if q.wide then x.a.2 else x.a.2.take (G.minBatch ρ))) _ _ _) :
        Ev E _ _ (maybe (many seat 256)) _ _)
      (Ev.want : Ev E _ (q.stuck = true) (sized 2) _ _).branch (fun _ => test_zero)
        (fun h => (g₀ Ev.want).as fun _ p => by simpa [pickEnd, Option.filter, h] using p)
        fun h => (h₄.two h₅).as fun _ ⟨_, _, e₁, p, p'⟩ => by
          have sub : (if q.wide then x.a.2 else x.a.2.take (G.minBatch ρ)).Sublist x.a.2 := by split_ifs; exacts [.refl _, List.take_sublist ..]
          have on := fun j g => (s.2.2.2 j (sub.subset g)).1
          have up := s.2.1.sublist sub
          simp only [pickEnd, Option.filter, decide_eq_true h, if_true, Option.elim]
          refine e₁ ▸ ⟨fun _ => p, p'.1, ⟨cnts_of p'.2 (on_length on (up.imp ne_of_lt)), on⟩, up, ?_, fun j g => ?_, ?_⟩
          · have := s.2.2.1; split_ifs; exacts [this, by simp [this]]
          · have := (s.2.2.2 j (sub.subset g)).2
            exact ⟨fun a => this (e' (by simp [a])), fun a => this (e' (by simp [a]))⟩
          · split_ifs; exacts [List.prefix_rfl, List.take_prefix ..]
    exact g.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

theorem tail_made : Made 10000 fun g => ∀ (G : Setup) [Fair G] E (z : ℕ → Search G) b ψ [Searches E z b ψ] ρ i (q : Selector G) a u s t w,
    sized b i a → home (G.minBatch ρ) u → seatSet (G.members ρ) s → sized (2 ^ 16 + 8) (places G ρ) t → planner ρ q w →
    Ev E (pair (pair (pair (pair a u) s) t) w) (pickEnd ρ q ((List.range ((apart (among q.disputes (q.outOf ρ (z i)))).length + 1)).reverse.findSome?
      (q.cand ρ (z i) (q.outOf ρ (z i))))) (picking ρ) g (2 ^ 39 + 2 ^ 33 + 258 * ψ) :=
  ⟨_, fun G _ E z b ψ _ ρ i q a u s t w h₀ h₁ h₂ h₃ h₄ => by
    have : Has _ i a := ⟨h₀⟩; have : Has home (G.minBatch ρ) u := ⟨h₁⟩; have : Has seatSet (G.members ρ) s := ⟨h₂⟩
    have : Has _ (places G ρ) t := ⟨h₃⟩; have : Has (planner ρ) q w := ⟨h₄⟩
    have n := h₄.neat
    have e : (q.blamed ++ q.suspects).toFinset ⊆ G.members ρ := fun j x => by
      simp only [List.mem_toFinset, List.mem_append] at x; exact x.elim (n.named.2 j) (n.suspects.2 j)
    have e₂ : places G ρ ≤ #(G.members ρ) - G.minBatch ρ := le_rfl
    have g₁ : Ev E (pair (pair (pair (pair a u) s) t) w) (q.outOf ρ (z i)) seatSet _ _ :=
      (Ev.want : Ev E _ ((i, q.disputes, places G ρ), q.queue.reverse, (q.blamed ++ q.suspects).toFinset) _ _ _).comp fun x y =>
        (leave_made.spec G E z b ψ ρ ⟨_, x, y⟩ n.pairs.2 e₂ (fun j x => n.queue.2 j (List.mem_reverse.1 x)) e).as
        fun _ x => by rw [Selector.outOf, leave_eq]; exact x
    have g := g₁.keep fun o ho =>
      have : Has seatSet (q.outOf ρ (z i)) o := ⟨ho⟩
      (Ev.want : Ev E (pair (pair (pair (pair (pair a u) s) t) w) o) (among q.disputes (q.outOf ρ (z i))) (duos (2 ^ 13)) _ _).keep fun x hx =>
        have : Has (duos (2 ^ 13)) (among q.disputes (q.outOf ρ (z i))) x := ⟨hx⟩
        have := ev_apart (ev_snd (E := E) (v := pair (pair (pair (pair (pair a u) s) t) w) o) hx) n.pairs.2.among
        have g₂ := (Ev.into' (inferInstance : Ev E (pair (pair (pair (pair (pair (pair a u) s) t) w) o) x)
          ((i, among q.disputes (q.outOf ρ (z i)), places G ρ - #(q.outOf ρ (z i))), apart (among q.disputes (q.outOf ρ (z i))),
            (G.members ρ \ q.outOf ρ (z i)).sort (· ≤ ·)) _ _ _)).comp (r' := maybe tried)
            (e' := best (z i) (among q.disputes (q.outOf ρ (z i))) (apart (among q.disputes (q.outOf ρ (z i)))) (places G ρ - #(q.outOf ρ (z i)))
              ((G.members ρ \ q.outOf ρ (z i)).sort (· ≤ ·)) ((apart (among q.disputes (q.outOf ρ (z i)))).length + 1)) fun x y => best_made.spec G E z b ψ ρ ⟨_, x, y⟩ n.pairs.2.among (by dsimp only; omega)
        (((Ev.want : Ev E _ (G.minBatch ρ) home _ _).two (Ev.want : Ev E _ q (planner ρ) _ _)).two g₂).comp
          fun _ ⟨_, y, e₁, ⟨u', t', e₂, p₁, p₂⟩, p₃⟩ => e₁ ▸ e₂ ▸ ends_made.spec G E ρ q (q.outOf ρ (z i))
            ((List.range ((apart (among q.disputes (q.outOf ρ (z i)))).length + 1)).reverse.findSome? (q.cand ρ (z i) (q.outOf ρ (z i))))
            u' t' y p₁ p₂ (by rw [show q.cand ρ (z i) (q.outOf ρ (z i)) = _ from funext fun j => cand_eq (z i)]; exact p₃)
            (fun x hx => let ⟨_, _, h⟩ := List.exists_of_findSome?_eq_some hx; cand_sound n.pairs.2 h) (leave_mono _ _ _ _ _)
    exact g.le (by simp only [wd_eq, widths]; omega), Sized.out.trans (by decide +kernel)⟩
theorem pick_empty (e : G.members ρ = ∅) [Fair G] (n : Neat ρ p) (x : Search G) : (p.pick ρ x).2 = none := by
  rw [pick_split]; dsimp only
  cases g : List.findSome? _ _ with
  | none => rfl
  | some u =>
    obtain ⟨j, -, h⟩ := List.exists_of_findSome?_eq_some g
    have s := cand_sound n.prep.pairs.2 h
    obtain ⟨i, q⟩ := List.exists_mem_of_length_pos (l := u.2) (by have := s.2.2.1; unfold Setup.minBatch at this; omega)
    have := (s.2.2.2 i q).1
    simp [e] at this
theorem pick_code (k : Kit G) : Made (2 ^ 15) fun c => ∀ E β π [Lends E G k β π] (z : ℕ → Search G) b ψ [Searches E z b ψ] ρ i (p : Selector G) a u w,
    home ρ a → sized b i u → planner ρ p w →
    Ev E (pair a (pair u w)) (p.pick ρ (z i)) (picking ρ) c (2 ^ 40 + 2 ^ 4 * π + 2 ^ 9 * ψ) :=
  ⟨_, fun E β π _ z b ψ _ ρ i p a u w h₀ h₁ h₂ => by
    have : Has home ρ a := ⟨h₀⟩
    have g₁ : Ev E (pair a (pair u w)) i (sized b) (.comp .fst .snd) 3 := ⟨_, _, rfl, h₁, le_rfl⟩
    have g₂ : Ev E (pair a (pair u w)) p (planner ρ) (.comp .snd .snd) 3 := ⟨_, _, rfl, h₂, le_rfl⟩
    have g₀ : Ev E (pair a (pair u w)) ρ home .fst 1 := ⟨_, _, rfl, h₀, le_rfl⟩
    have g₅ : Ev E (pair a (pair u w)) (G.members ρ) seatSet _ _ := Ev.want
    have full (M : Manned G ρ) :=
      have g₃ : Ev E (pair a (pair u w)) (G.minBatch ρ) home _ _ := Ev.into' Ev.wantCode
      have g₄ : Ev E (pair a (pair u w)) (G.f ρ) home _ _ := Ev.into' Ev.wantCode
      have g₆ : Ev E (pair a (pair u w)) (places G ρ) (sized (2 ^ 16 + 8)) _ _ := Ev.into' (by unfold places; exact Ev.wantCode)
      have g₇ := ((g₄.two g₆).two g₂).comp fun _ ⟨_, w, e, ⟨u, t, e', p₁, p₂⟩, p₃⟩ => e ▸ e' ▸ prep_made.spec G E ρ p u t w p₁ p₂ p₃
      ((((g₁.two g₃).two g₅).two g₆).two g₇).comp (e' := p.pick ρ (z i)) (r' := picking ρ)
        fun _ ⟨_, w, e₁, ⟨_, t, e₂, ⟨_, s, e₃, ⟨a, u, e₄, p₁, p₂⟩, p₃⟩, p₄⟩, p₅⟩ =>
        e₁ ▸ e₂ ▸ e₃ ▸ e₄ ▸ tail_made.spec G E z b ψ ρ i (p.prep ρ) a u s t w p₁ p₂ p₃ p₄ p₅
    have g := g₅.branch (p := (G.members ρ).Nonempty) (e := p.pick ρ (z i)) (r := picking ρ) (c'' := .pair (.num 0) (.num 0)) (m'' := 3)
      (fun _ q => by rw [q.1, not_nonempty_iff_eq_empty]; exact ⟨fun e => Inj.out (e.trans (by simp [code])), fun e => by simp [e, code]⟩)
      (fun e => full ⟨e⟩) fun e => ⟨_, _, rfl, by
        have := pick_empty (not_nonempty_iff_eq_empty.1 e) h₂.neat (z i)
        exact ⟨fun q => by simp [this] at q, by rw [this]; rfl⟩, le_rfl⟩
    exact g.le (by simp only [wd_eq, widths, show Nat.size 63 = 6 from rfl]; omega), Sized.out.trans (by decide +kernel)⟩

theorem cover_isSome (x y : Search G) (e : ℤ) : (x.cover l e).isSome = (y.cover l e).isSome := by
  have key (x y : Search G) (h : (x.cover l e).isSome) : (y.cover l e).isSome :=
    let ⟨U, g⟩ := Option.isSome_iff_exists.1 h; search_isSome y ((x.least l e).1 U g).1.1 ((x.least l e).1 U g).2
  exact Bool.eq_iff_iff.2 ⟨key x y, key y x⟩
theorem leave_any (x y : Search G) (e : ℤ) : ∀ (l : List (Party G)) out, leave p x e l out = leave p y e l out
  | [], _ => rfl
  | i :: l, out => by rw [leave, leave, cover_isSome x y, leave_any x y e l]
theorem pick_any (p : Selector G) (x y : Search G) : (p.pick ρ x).2 = none ↔ (p.pick ρ y).2 = none := by
  have key (x : Search G) : (p.pick ρ x).2 = none ↔ (p.prep ρ).stuck = true ∨
      ∀ j < (apart (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ x))).length + 1, ((p.prep ρ).cand ρ x ((p.prep ρ).outOf ρ x) j).isSome = false := by
    rw [pick_split]; dsimp only
    cases e : List.findSome? _ _ with
    | none => simpa using .inr (by simpa using e)
    | some u =>
      obtain ⟨j, h, g⟩ := List.exists_of_findSome?_eq_some e
      cases s : (p.prep ρ).stuck
      · simpa [Option.filter] using ⟨j, by simpa using h, by simp [g]⟩
      · simp [Option.filter]
  rw [key, key, show (p.prep ρ).outOf ρ x = (p.prep ρ).outOf ρ y from leave_any ..]
  simp only [Selector.cand, Option.isSome_map, cover_isSome x y]
end MoulinHelped.Counted.Cheaters.Judge
