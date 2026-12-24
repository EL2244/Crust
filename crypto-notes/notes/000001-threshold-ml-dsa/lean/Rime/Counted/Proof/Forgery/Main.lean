import Rime.Counted.Proof.Forgery.Step
open Cost Rime.Counted.Outer Rime.Counted.Protocol
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Forgery
open Classical Finset Function Common Cost.Val Rime.Keygen Rime.Keygen.Shell
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Mark)
open Cost.Data (code)
open Rime.Counted.Outer
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {δ : ℝ≥0∞} {θ : Ghost x} {v w : Val} {c c' : Code} {a b j m n m' : ℕ} {α : Type}

abbrev stepped' : Cost.Rep (Option (Message x.G × Option (Run x.G))) := maybe (both message (maybe inst))
abbrev bodyC : Code := .comp .snd (.comp .fst (.comp .snd .snd))
abbrev entryC (c : Code) : Code := .pair (.pair .fst (.comp .fst (.comp .fst c))) (.num 0)
abbrev markCode : Code := pick (.comp .fst (.comp .fst (.comp .snd .snd))) [.num 0, .num 0, entryC (.comp .snd bodyC), .num 0, .num 0,
  entryC (.comp .snd (.comp .snd (.comp .snd bodyC))), .num 0] 0
theorem mark_ev {i : Party x.G} {o u} (hi : sized 4 i u) (h : stepped' o w) : Ev E (pair u w) (markIn i o) (many (sized 1034) 1) markCode 200 := by
  have one : ∀ s : Mark Bytes, MarkOk s → many (sized 1034) 1 [(i, s.1.1)] (pair (pair u (code s.1.1)) (num 0)) := fun s g =>
    many.cons ⟨by rw [hi.1]; rfl, by
      have := hi.2; have := g.1; change u.size + ((code s.1.1.1).size + (code s.1.1.2).size + 1) + 1 ≤ _
      rw [Cost.Met.bytes_size, Cost.Met.bytes_size]; omega⟩ (many_nil.2 rfl)
  obtain _ | ⟨y, a⟩ := o
  · obtain rfl : w = num 0 := h
    exact (Ev.pick (k := 0) (m := 7) rfl rfl (Ev.by (n := 1) rfl (many_nil.2 rfl))).le (by decide)
  obtain ⟨p, q, rfl⟩ : ∃ p q, w = pair p (pair (code y) q) := by
    obtain ⟨a, ⟨⟨b, -⟩, -⟩, -⟩ := h
    rcases w with _ | ⟨p, _ | ⟨_, q⟩⟩
    · cases a
    · cases y <;> cases b
    · exact ⟨p, q, congrArg (fun u => pair p (pair u q)) b⟩
  have g := h.2.1.2
  cases y with
  | two e => exact (Ev.pick (k := 2) (m := 7) rfl rfl (Ev.by (n := 30) rfl (one _ g))).le (by decide)
  | certification a b e => exact (Ev.pick (k := 5) (m := 7) rfl rfl (Ev.by (n := 30) rfl (one _ g))).le (by decide)
  | one => exact (Ev.pick (k := 1) (m := 7) rfl rfl (Ev.by (n := 1) rfl (many_nil.2 rfl))).le (by decide)
  | three => exact (Ev.pick (k := 3) (m := 7) rfl rfl (Ev.by (n := 1) rfl (many_nil.2 rfl))).le (by decide)
  | four => exact (Ev.pick (k := 4) (m := 7) rfl rfl (Ev.by (n := 1) rfl (many_nil.2 rfl))).le (by decide)
  | failed => exact (Ev.pick (k := 6) (m := 7) rfl rfl (Ev.by (n := 1) rfl (many_nil.2 rfl))).le (by decide)
instance {i : Party x.G} {o} [h : Ev E v i (sized 4) c m] [h' : Ev E v o stepped' c' m'] :
    Ev E v (markIn i o) (many (sized 1034) 1) (.comp markCode (.pair c c')) (m + m' + 1 + 200 + 1) :=
  (h.two h').comp fun _ ⟨_, _, e, p, q⟩ => e ▸ mark_ev p q
theorem quiet_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {g : (z : Q) → Prog Q' R' (R z)} (h : ∀ z, ∃ y, ∃ k : R' y → R z, g z = .ask y fun r => .ret (k r))
    {o} : ∀ {p : Prog Q R α} {n}, Law.Plain o p n → NoDraw (p.via g)
  | .ret _, _, _ => trivial
  | .ask z _, _, u => by obtain ⟨y, k, e⟩ := h z; rw [Prog.via, e]; exact fun r => quiet_via h (u.2.2 _)
theorem plan_ex {p : Description x.G} {i y r} (h : Cost.Ex E δ (widePort θ φ) v ((Run.step p 0 i y r).run.via (party true i)) stepped' c n) :
    Cost.Ex E δ (widePort θ φ) v ((plan p i y r).run.via (priv i)) (fun j w => stepped' (given (j.map (·.1))) w ∧
           signedBy i (j.map (·.1)) = markIn i (given (j.map (·.1)))) c n := by
  have q : NoDraw ((plan p i y r).run.via (priv (T := x.T) i)) := quiet_via (fun z => by
    rcases z with z | _ | _ | _
    cases z
    all_goals exact ⟨_, _, rfl⟩) (pl_plan p i y r)
  have k := h.out
  rw [← step_given] at k
  exact ⟨(sim_leaves (unmap none q k) (leaves_via _ (plan_marks p i y r))).mono fun _ _ _ ⟨⟨a, b⟩, d⟩ => ⟨⟨a, d⟩, b⟩⟩
theorem count_set {l : List (Party x.G × α)} {i y} (h : l[m]? = some (i, y)) (y' : α) (k : Party x.G) :
    (l.set m (i, y')).countP (·.1 = k) = l.countP (·.1 = k) := by
  have e (l : List (Party x.G × α)) : l.countP (·.1 = k) = (l.map (·.1)).countP (· = k) := by rw [List.countP_map]; rfl
  obtain ⟨g, g'⟩ := List.getElem?_eq_some_iff.1 h
  rw [e, e, List.map_set, show i = (l.map (·.1))[m]'(by simpa using g) by simp [g'], List.set_getElem_self]
theorem step_plays (x : Caps) : Plays x (fun y : ℕ × Rime.Reply x.G => .step y.1 y.2) 310000 fun φ =>
    (Protocol.stepPrice x).at φ + (spillPrice x).at φ + 9 * φ.β + 5000 := by
  apply Exists.intro; refine ⟨fun E φ L ψ δ θ ⟨m, r⟩ e P j s u t hj ⟨_, e', ⟨hu, hb⟩, _⟩ h => ?_, ?_⟩
  · dsimp only at *
    cases e'; subst hu; subst e
    simp only [size_pair] at hb
    have : Has _ (parts s) t := ⟨h.2⟩
    have := var_code (v := pair (code (3, m, r)) t) (y := m) (b := (textFees ψ).β) arg₁ (by omega) fun _ => rfl
    have := var_code (v := pair (code (3, m, r)) t) (y := r) (b := (textFees ψ).β) rest₂ (by omega) fun _ => rfl
    obtain ⟨g, e⟩ := working_step s (m := m) (r := r) fun i a e => have := h.1.good _ (List.mem_of_getElem? e); ⟨this, h.1.vk ▸ P.vk i this⟩
    rw [e]
    refine' Ex.mono (ex_elim (E := E) (v := pair (code (3, m, r)) t) (o := (parts s).2.1) inferInstance (Ex.pure (h := ev_same (k := 0) (y := none) (r := maybe message) rfl h)) fun p pw hp _ => ?a) (fun _ _ => id) ?b
    case a =>
      have : Has _ p pw := ⟨hp⟩
      refine' ex_elim (o := (parts s).2.2.1.2.1 m) inferInstance (Ex.pure (h := evAfter (c' := .fst) (ev_same (k := 0) (y := none) (r := maybe message) rfl h) rfl)) fun z zw hz ez => ?c1
      case c1 =>
        have : Has _ z zw := ⟨hz⟩
        refine' ex_elim inferInstance (Ex.pure (h := evAfter (c' := .comp .fst .fst) (ev_same (k := 0) (y := none) (r := maybe message) rfl h) rfl)) fun a aw ha ea => ?c2
        case c2 =>
          have : Has _ a aw := ⟨ha⟩
          refine' Outer.ex_bind (plan_ex inferInstance) fun o ow ⟨ho, eo⟩ => ?c3
          case c3 =>
            rw [eo, ← party_false]
            generalize given (o.map (·.1)) = o' at ho ⊢
            have : Has _ o' ow := ⟨ho⟩
            refine' ex_map (r := maybe message) (Ex.mono inferInstance (fun _ _ => id) le_rfl) fun y yw hy => ?c4
            case c4 =>
              have : Has _ y yw := ⟨hy⟩
              have k : Ev E (pair (pair (pair (pair (pair (pair (code (3, m, r)) t) pw) zw) aw) ow) yw) (y, (parts s).1, (parts s).2.1, ((parts s).2.2.1.1,
                update (parts s).2.2.1.2.1 m (some (z.1, o'.bind (·.2))), (parts s).2.2.1.2.2), (parts s).2.2.2.1, (parts s).2.2.2.2.1, (parts s).2.2.2.2.2.1,
                markIn z.1 o' ++ (parts s).2.2.2.2.2.2.1, (parts s).2.2.2.2.2.2.2) (both (maybe message) (partsAt θ (textFees ψ) j j j (2 * j))) _ _ := Ev.want
              refine k.as fun w g => ⟨g.1, ⟨h.1.1, h.1.2, h.1.3, fun y e => ?_⟩, ?_⟩
              · rcases List.mem_or_eq_of_mem_set e with e | rfl
                exacts [h.1.good y e, h.1.good z (List.mem_of_getElem? ez)]
              · have := parts_le g.2 (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _) (d' := 2 * (j + 1))
                simpa only [parts, List.length_set, get_set (List.getElem?_eq_some_iff.1 ez).1, count_set (i := z.1) (y := z.2) ez] using this
    case b => simp only [size_small]; omega
  · exact Sized.out.trans (by decide +kernel)

def halves : List Bytes := Whole.tags.map fun s => (Encoding.padded s).take 32
theorem halves_size : halves.length ≤ 72 ∧ ∀ y ∈ halves, (code y).size ≤ 258 := ⟨by decide +kernel, fun y h => by
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 h
  rw [Cost.Met.bytes_size, List.length_take]; omega⟩
theorem ev_keys {l : List Bytes} (h : l.length ≤ 72 ∧ ∀ y ∈ l, (code y).size ≤ 258) : Ev E v l (many (sized 258) 72) (Protocol.fixed l 18649) 18649 :=
  ev_fixed ((Cost.Met.list_size _ h.2).trans (by have := h.1; omega)) ((many_code fun y g => ⟨rfl, h.2 y g⟩).le h.1)
instance evHalves : Ev E v halves (many (sized 258) 72) (Protocol.fixed halves 18649) 18649 := ev_keys halves_size
theorem half_made : Made 18800 fun c => ∀ E (rho : Key), Ev E (code rho) (Whole.Half rho) (sized 2) c 61000 := by
  apply Exists.intro; refine ⟨fun E rho => ?_, ?_⟩
  · have : Has (sized 258) rho (code rho) := ⟨rfl, (key_size rho).le⟩
    refine ((inferInstance : Ev E (code rho) (∃ y ∈ halves, y = rho.bytes) _ _ _).test ⟨fun ⟨_, a, b⟩ => let ⟨s, c, d⟩ := List.mem_map.1 a
      ⟨s, c, b.symm.trans d.symm⟩, fun ⟨s, a, b⟩ => ⟨_, List.mem_map.2 ⟨s, a, rfl⟩, b.symm⟩⟩).le ?_
    simp only [show Nat.size 72 = 7 from rfl]; omega
  · exact Sized.out.trans (by decide +kernel)
instance evHalf {rho : Key} [h : Ev E v rho (sized a) c m] : Ev E v (Whole.Half rho) (sized 2) (.comp half_made.code c) (m + 61000 + 1) :=
  h.comp fun _ g => g.1 ▸ half_made.spec E rho
theorem recover_plays (x : Caps) : Plays x (fun y : Party x.G × RecoveryData x.G => .recover y.1 y.2) 180000 fun φ =>
    (recoverPrice x).at φ + unboxedPrice.at φ + 22 * φ.β + 66000 := by
  apply Exists.intro; refine ⟨fun E φ L ψ δ θ ⟨i, r⟩ e P j s u t hj ⟨_, e', ⟨hu, hb⟩, _⟩ h => ?_, ?_⟩
  · dsimp only at *
    cases e'; subst hu; subst e
    simp only [size_pair, size_nat, size_small] at hb
    have := Outer.wd_le hj
    have : Has _ (parts s) t := ⟨h.2⟩
    have := var_code (v := pair (code (4, i, r)) t) (y := i) (b := 4) arg₁ (party_size L.row i) fun _ => rfl
    have := var_code (v := pair (code (4, i, r)) t) (y := r) (b := (textFees ψ).β) rest₂ (by omega) fun _ => rfl
    have no : ∀ {u}, Ev E (pair u t) ((false, []), s) (both (sized (α := Bool × Bytes) (2 ^ 13)) (st θ (textFees ψ) (j + 1)))
      (.pair (.pair (.num 0) (.num 1)) .snd) 6 := ⟨_, _, rfl, ⟨⟨rfl, show 4 ≤ _ by norm_num⟩, h.mono (by omega)⟩, le_rfl⟩
    rw [working_recover, h.1.seed, ← party_false]
    refine' Ex.mono (ex_elim (E := E) (v := pair (code (4, i, r)) t) (o := (parts s).2.1) inferInstance (Ex.pure (h := no)) fun p pw hp _ => ?a) (fun _ _ => id) ?b
    case a =>
      have : Has _ p pw := ⟨hp⟩
      refine' ex_if inferInstance (n' := (recoverPrice x).at (textFees ψ) + unboxedPrice.at (textFees ψ) + 22 * (textFees ψ).β + 65000)
        (fun _ => Ex.mono (Outer.ex_bind (r := maybe (both group holder)) (inferInstance : Cost.Ex E δ _ _ ((recover p (0 : Key) i r).run.via (party false i)) _ _ _)
          fun o ow ho => ?c) (fun _ _ => id) ?d) fun _ => Ex.pure (h := (evAfter (c' := .fst) no rfl).le (by omega))
      case c =>
        have : Has _ o ow := ⟨ho⟩
        refine' ex_map (r := maybe (sized 3842)) (inferInstance : Cost.Ex E δ _ _ (o.elim ((unboxed p (0 : Key) i r).run.via (party false i)) fun _ => pure none) _ _ _)
          fun b bw hb => ?e
        case e =>
          have : Has _ b bw := ⟨hb⟩
          have k : Ev E (pair (pair (pair (pair (code (4, i, r)) t) pw) ow) bw) (Outer.whole (o.isSome, b.getD []),
            if o.isSome ∧ Whole.Half r.publicValues.rho then (parts s).1.elim (some r) some else (parts s).1, (parts s).2.1, (parts s).2.2.1,
            o.elim (parts s).2.2.2.1 fun y => ((parts s).2.2.2.1.1 + 1, update (parts s).2.2.2.1.2 (parts s).2.2.2.1.1 (some y)), (parts s).2.2.2.2)
            (both (sized (2 + max 3842 2 + 1)) (partsAt θ (textFees ψ) j j (max j (j + 1)) (2 * j))) _ _ := Ev.want
          refine k.as fun w g => ⟨sized_le (by decide) g.1, ⟨h.1.1, h.1.2, h.1.3, h.1.4⟩, ?_⟩
          · have := parts_le g.2 (Nat.le_succ _) (Nat.le_succ _) (c' := j + 1) (by simp) (d' := 2 * (j + 1))
            convert this using 1
            cases o <;> cases e : s.1 <;> simp [parts, get_append, e]
      case d => simp only [wd_small]; omega
    case b => omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Forgery
