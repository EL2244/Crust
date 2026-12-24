import MoulinMajority.Counted.Proof.Coordinator.HubLogLow
import MoulinMajority.Counted.Proof.Coordinator.HubLogWords
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.OnBytes (Log)
open MoulinMajority.Counted.Programs.Safe (exLe exBind exMap evIte)
variable {G : Setup} {k : Kit G} {X Y : Type} {E : Library} {δ : ENNReal} {φ : Fees} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' n β π : ℕ}
variable {s : Log G}

theorem evLog {stamp : Party G → ℕ} {c₀ c₁ c₂ c₃ : Code} {m₀ m₁ m₂ m₃ : ℕ} (e : ∀ h, stamp h ≤ s.parties.length)
    (e' : ∀ c, c ∈ s.dead ↔ ∃ i ∈ s.parties[c]?, c < stamp (k.host i)) (h₀ : Ev E v s.parties.length (upto n) c₀ m₀)
    (h₁ : Ev E v (fun c : ℕ => s.parties[c]?) (table (maybe seat)) c₁ m₁) (h₂ : Ev E v stamp (table cnt) c₂ m₂) (h₃ : Ev E v s.cut asSet c₃ m₃) :
    Ev E v s (log k n) (.pair c₀ (.pair c₁ (.pair c₂ c₃))) (m₀ + m₁ + m₂ + m₃ + 3) :=
  ((h₀.two (h₁.two (h₂.two h₃))).as (by
    rintro _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, p₂, p₃⟩; exact ⟨stamp, ⟨p₀, p₁, p₂, p₃⟩, e, e'⟩)).le (by omega)
theorem evLen (h : Ev E v s (log k n) c m) : Ev E v s.parties.length (upto n) (.comp .fst c) (m + 2) :=
  h.comp fun _ ⟨_, p, _⟩ => ⟨_, 1, rfl, p.1, le_rfl⟩
theorem evSeats (h : Ev E v s (log k n) c m) : Ev E v (fun c : ℕ => s.parties[c]?) (table (maybe seat)) (.comp (placeCode 1) c) (m + 4) :=
  h.place 1 fun _ ⟨_, p, _⟩ => p.2.1
theorem evCut (h : Ev E v s (log k n) c m) : Ev E v s.cut asSet (.comp (.comp .snd (.comp .snd .snd)) c) (m + 6) :=
  h.comp fun _ ⟨_, p, _⟩ => ⟨_, 5, rfl, p.2.2.2, le_rfl⟩
theorem uptoCnt (e : n < 2 ^ 300) (h : upto n i w) : cnt i w := h.1 ▸ cnt_of (h.2.trans_lt e)
theorem evFst {x : X} {r : _root_.Cost.Rep X} (h : r x v) : Ev E (pair v w) x r .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
theorem pushed_made (k : Kit G) : Made 300 fun g => ∀ E n (s : Log G) o ws wo, n < 2 ^ 299 → log k n s ws → maybe seat o wo →
    Ev E (pair ws wo) (pushed s o) (log k (n + 1)) g (2 ^ 11) := by
  apply Exists.intro; refine ⟨fun E n s o ws wo e hs ho => ?_, ?_⟩
  · obtain ⟨stamp, p, q, q'⟩ := id hs
    refine' (Ev.caseOption (pushed s) (ev_snd ho) (evFst ((hs.mono (Nat.le_succ n)).kin ⟨List.append_nil _, rfl, rfl⟩)) fun z => ?b).le ?c
    case b =>
      have L : Ev E (pair (pair ws wo) z.w) s (log k n) (.comp .fst .fst) 3 := ⟨_, _, rfl, hs, le_rfl⟩
      have N : Ev E _ s.parties.length cnt _ _ := (evLen L).as fun _ => uptoCnt (by omega)
      have C := evCut L
      refine' evLog (s := pushed s (some z.a)) (stamp := stamp) (fun h => by have := q h; simp [pushed]; omega) (fun c => ?d)
        ((inferInstance : Ev E _ (s.parties.length + 1) (sized _) _ _).as fun _ t => ⟨by simpa [pushed, code] using t.1, by have := p.1.2; simp [pushed]; omega⟩)
        (table.put (evSeats L) N ((ev_snd z.ok).tag (y := some z.a) 1 fun _ => holds_some) (by simp [pushed]) fun c g => ?e)
        (⟨_, 9, rfl, p.2.2.1, le_rfl⟩ : Ev E _ _ _ (.comp (placeCode 2) (.comp .fst .fst)) 9) C
      case d =>
        refine (q' c).trans ?_
        rcases lt_trichotomy c s.parties.length with g | g | g
        · simp [pushed, List.getElem?_append_left g]
        · subst g; have := q (k.host z.a); simp [pushed]; omega
        · simp [pushed, List.getElem?_eq_none g.le, List.getElem?_eq_none (show (s.parties ++ [z.a]).length ≤ c by simp; omega)]
      case e =>
        rcases lt_or_gt_of_ne g with g | g
        · simp [pushed, List.getElem?_append_left g]
        · simp [pushed, List.getElem?_eq_none g.le, List.getElem?_eq_none (show (s.parties ++ [z.a]).length ≤ c by simp; omega)]
    case c => simp only [sizes]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem cutAt_made (k : Kit G) : Made 400 fun g => ∀ E β π [Lends E G k β π] n (s : Log G) o ws wo, log k n s ws → maybe (sized β) o wo →
    Ev E (pair ws wo) (cutAt s o) (log k n) g (2 ^ 11 + 4 * π) := by
  apply Exists.intro; refine ⟨fun E β π L n s o ws wo hs ho => ?_, ?_⟩
  · obtain ⟨stamp, p, q, q'⟩ := id hs
    have := L.large.2.1
    have same (o) (e : ∀ c ∈ o, c ∈ s.dead → s.parties[c]? = none) {w} (h : log k n s w) : log k n (cutAt s o) w :=
      h.kin ⟨rfl, rfl, union_eq_left.2 fun j g => by
        obtain ⟨c, g₀, g₁, g₂⟩ := (mem_filter.1 g).2; rw [e c g₀ g₁] at g₂; cases g₂⟩
    refine' (Ev.caseOption (cutAt s) (ev_snd ho) (evFst (same none (by simp) hs)) fun z => ?b).le ?c
    case b =>
      have L : Ev E (pair (pair ws wo) z.w) s (log k n) (.comp .fst .fst) 3 := ⟨_, _, rfl, hs, le_rfl⟩
      refine' Ev.caseOption (o := s.parties[z.a]?) (r := fun i u => seat i u ∧ s.parties[z.a]? = some i)
        (r' := fun o u => s.parties[z.a]? = o → log k n (cutAt s (some z.a)) u) id
        ((evGet (evSeats L) (ev_snd z.ok)).as fun _ t => ?d) (L.as ?e) (fun i => ?f) |>.as fun _ t => t rfl
      case d => generalize s.parties[z.a]? = o at t; cases o; exacts [t, ⟨t.1, t.2, rfl⟩]
      case e => exact fun _ t g => same _ (fun c e _ => by cases e; exact g) t
      case f =>
        have L' := L.inRound (s := i.w)
        have I := ev_snd (E := E) (v := pair (pair ws wo) z.w) i.ok.1
        have C : Ev E (pair (pair (pair ws wo) z.w) i.w) z.a (sized β) (.comp .snd .fst) 3 := ⟨_, _, rfl, z.ok, le_rfl⟩
        have T : Ev E (pair (pair (pair ws wo) z.w) i.w) stamp (table cnt) (.comp (placeCode 2) (.comp .fst (.comp .fst .fst))) 11 :=
          ⟨_, _, rfl, p.2.2.1, le_rfl⟩
        have S := evGet T (evHost (h := I))
        refine' (inferInstance : Ev E _ (z.a < stamp (k.host i.a)) (sized 2) _ _).branch (fun _ => test_zero) (fun g => ?g) fun g => ?no
        case g =>
          have h₀ := evLen L'; have h₁ := evSeats L'
          refine (evLog (s := cutAt s (some z.a)) q q' h₀ h₁ T ((evCut L').insert I fun y => ?_)).as fun _ t _ => t
          have := (q' z.a).2 ⟨_, i.ok.2, g⟩
          simp [cutAt, i.ok.2, this, eq_comm, or_comm]
        case no =>
          exact L'.as fun _ t _ => same _ (fun c e d => by
            cases e; obtain ⟨i', e, d⟩ := (q' _).1 d; cases i.ok.2.symm.trans e; exact absurd d g) t
    case c => omega
  · exact Sized.out.trans (by decide +kernel)
theorem grown_made (k : Kit G) : Made 600 fun g => ∀ E β [Fair G] n (s : Log G) (x : ByteMove G) y ws wy, log k n s ws → ¬ x.isOra →
    (code x).size ≤ β → realReply x y wy → Ev E (pair (pair ws wy) (code x)) (grown s x y) (maybe seat) g (2 ^ 9 + 2 * β) :=
  ⟨byMove (.num 0) (.ite (.comp .snd .fst) (.pair (.num 1) second) (.num 0)) (.num 0) (.num 0)
      (.ite (.comp .snd .fst) (ap .get (.comp (placeCode 1) (.comp .fst .fst)) second) (.num 0)), fun E β _ n s x y ws wy hs o hx hy =>
    (evByMove (m := 30 + 2 * β) (by
      cases x
      case start j d =>
        cases y <;> obtain ⟨rfl, -⟩ := hy
        · exact ⟨_, _, run_else rfl rfl, rfl, by simp only [Nat.size_zero]; omega⟩
        · exact ⟨_, _, run_then rfl (fun e => Val.noConfusion e) rfl, ⟨rfl, rfl, seat_size j⟩, by simp; omega⟩
      case sign c d =>
        cases y <;> obtain ⟨rfl, -⟩ := hy
        · exact ⟨_, _, run_else rfl rfl, rfl, by simp only [Nat.size_zero]; omega⟩
        · obtain ⟨_, p, -⟩ := hs
          exact ⟨_, _, run_then rfl (fun e => Val.noConfusion e) rfl, p.2.1 c, by
            have : (code c).size ≤ β := (le_pair (le_pair hx).2).1; change 3 + (3 + 3 + 1 + 5 + 1 + 2 * (code c).size + 1) + 1 ≤ _; omega⟩
      all_goals exact ⟨_, 1, rfl, rfl, by omega⟩)).le (by omega), by decide +kernel⟩
theorem pushed_length (s : Log G) (o) : s.parties.length ≤ (pushed s o).parties.length ∧ (pushed s o).parties.length ≤ s.parties.length + 1 := by
  cases o <;> simp [pushed]
theorem logged_made (k : Kit G) : Made (2 ^ 11) fun g => ∀ E β π [Lends E G k β π] δ φ n (s : Log G) (x : ByteMove G) ws, n < 2 ^ 299 →
    log k n s ws → ¬ x.isOra → (code x).size ≤ β → Ex E δ (downPort G β φ) (pair ws (code x)) (logged k x s)
      (fun r u => _root_.Cost.both (realReply x) (log k (n + 1)) r u ∧ s.parties.length ≤ r.2.parties.length ∧ r.2.parties.length ≤ s.parties.length + 1) g
      (2 ^ 13 + 8 * π + φ.move) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ n s x ws e hs o hx => ?_, ?_⟩
  · have := L.large.2.1
    refine' exLe (Safe.onAsk (exMove o (ev_snd ⟨rfl, hx⟩)) fun y => Safe.exRet ?a) ?b
    case a =>
      have S : Ev E (pair (pair ws (code x)) y.w) s (log k n) (.comp .fst .fst) 3 := ⟨_, _, rfl, hs, le_rfl⟩
      have A := use2 S (numOf_made.spec G E ws β x hx).inRound ((cutAt_made k).spec E β π n s _)
      have B : Ev E (pair (pair ws (code x)) y.w) (grown s x y.a) (maybe seat) _ _ :=
        Ev.comp (e := ()) (r := same (pair (pair ws y.w) (code x))) (c := .pair (.pair (.comp .fst .fst) .snd) (.comp .snd .fst)) ⟨_, 9, rfl, rfl, le_rfl⟩
          fun _ g => g ▸ (grown_made k).spec E β n s x y.a ws y.w hs o hx y.ok
      exact ((ev_snd y.ok).two (use2 A B fun u w => (pushed_made k).spec E n _ _ u w e)).as fun _ ⟨_, _, g, p, q⟩ =>
        ⟨g ▸ ⟨p, q.kin (noted_kin ..)⟩, (noted_kin (k := k) s x y.a).1 ▸ pushed_length (cutAt s (numOf x)) _⟩
    case b => omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Coordinator
