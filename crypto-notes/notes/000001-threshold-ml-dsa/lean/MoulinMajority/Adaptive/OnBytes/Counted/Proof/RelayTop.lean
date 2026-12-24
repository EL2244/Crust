import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayPass
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayStep
import MoulinMajority.Counted.Proof.Programs.SafeMany
/-! # The certificate of the relay -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open MoulinMajority.Counted.Programs (size_le_of_lt)
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}
variable (k : Kit G) {z : HiddenStore G × Memo}

abbrev viewCode : Code := .pair (getCode 0 .snd) (.pair (getCode 1 .snd) (.pair (getCode 2 .snd) (.pair (getCode 3 .snd)
  (.pair (.comp (placeCode 0) .fst) (.num 0)))))
theorem ev_view (h : kept β j p z w) : Ev E w z (fun z => Viewed z.1 z.2) viewCode 60 :=
  ⟨_, _, rfl, ⟨⟨h.2.2.2 0, h.2.1.blocks.1⟩, ⟨h.2.2.2 1, h.2.1.blocks.2⟩, h.2.2.2 2, h.2.2.2 3, h.1.1⟩, by simp only [Val.snd, Val.size]; decide +kernel⟩
/-- The state holds the view, the facts with the store, and the owners. The credit pays for the falls and the runs to come. -/
def state (β n j c : ℕ) : Rep ((HiddenStore G × Memo) × Owners G) := fun x t => Viewed x.1.1 x.1.2 t.fst ∧ owners n x.2 t.snd.snd ∧
  ∃ p, kept β j p x.1 t.snd.fst ∧ 32 * big β * p + owed n x.2 ≤ c
abbrev storeCode : Code := putCode 27 (putCode 25 (putCode 4 (.num 0) .id) (.pair (.num 1) (.num 0))) (.num (2 ^ 25))
theorem ev_empty {x : Party G → Dig} (h : table (sized 514) x w) (l : 2 ≤ β) : Ev E w ({ seeds := x } : HiddenStore G) (store β 0 0) storeCode 100 := by
  refine ⟨(((num 0).put (num 4).path w).put (num 25).path (pair (num 1) (num 0))).put (num 27).path (num (2 ^ 25)), _, rfl,
    ⟨⟨by simp, ⟨rfl, rfl, rfl⟩, ⟨le_rfl, le_rfl⟩, nofun, nofun, nofun, nofun, ⟨.nil, nofun⟩, ⟨nofun, nofun⟩, by simp, nofun,
      fun e => absurd e (lt_irrefl _), nofun⟩, by simp [weight, mass, encsOf, edgesOf, madeOf, ownedBy, HiddenStore.unopened], fun i => ?_⟩,
    by simp only [Val.snd, Val.fst, Val.size]; decide +kernel⟩
  rw [get_put, get_put, get_put, get_zero]
  have z : cnt (0 : ℕ) (num 0) := ⟨rfl, by decide⟩
  unfold slot; split <;> try simp only [num.injEq, Nat.reduceEqDiff, if_false, if_true]
  case h_5 => exact h
  case h_26 => exact ⟨sized_pack.2 ⟨rfl, l⟩, rfl, Nat.le_add_left 1 β⟩
  all_goals first | exact ⟨rfl, le_rfl⟩ | trivial | exact rfl | exact asSet_zero nofun | exact fun _ => (get_zero _).symm ▸ z |
    exact fun _ => get_zero _ | exact fun _ => (get_zero _).symm ▸ many_nil.2 rfl
theorem first_made : Made 70000 fun g => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) n v,
    Cost.Ex E δ J v ((fun y => (y.1, (y.2, ({} : Memo)), (([], []) : Owners G))) <$> HiddenStore.first k)
      (Cost.both hostKeys (state β n 0 (2 ^ 15 * n))) g (2 ^ 97 + 4 * π + (2 ^ 16 + 4 * π) * G.n) := by
  apply Exists.intro; refine ⟨fun E β π L δ Q R J n v => ?_, ?_⟩
  · have s := Code.Safe.seats_lt (E := E) (k := k)
    have (v : Val) : Up E v G.n G.n (.num (G.n % 2 ^ 256)) 258 :=
      ⟨by rw [Nat.mod_eq_of_lt s]; exact ⟨_, _, rfl, ⟨rfl, le_rfl⟩, (size_le_of_lt s).trans (by decide)⟩⟩
    apply exLe
    · apply exAs ((fun x : Party G → Dig => (fun h => (k.K.gen (x h)).1, (({ seeds := x } : HiddenStore G), ({} : Memo)), (([], []) : Owners G))) <$>
        sample (unif _)) rfl
      apply exMap (r := table (sized 514)) inferInstance
      intro z
      have K : Ev E (pair v z.w) (({ seeds := z.a } : HiddenStore G), ({} : Memo)) (kept β 0 0) _ _ :=
        ((((MoulinMajority.Counted.Programs.backTabs_made.spec E _).comp (e' := ()) (r' := fun _ => facts ⟨[], {}⟩) (m' := 20)
          (c' := .pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair .id (.num 0))))) fun _ g => ⟨_, _, rfl, facts_start g, by decide⟩).two
          ((ev_snd z.ok).comp fun _ g => ev_empty g (by have := L.large; omega))).as fun _ ⟨_, _, e, g, g'⟩ => e ▸ ⟨g, g'⟩)
      refine ev_both (Ev.unload (f := fun h => (k.K.gen (z.a h)).1) (r := sized (2 ^ 17)) (evTab fun _ => Ev.want)) 
        (K.comp (c' := .pair viewCode (.pair .id (.num 0))) (m' := 60 + (1 + 1 + 1) + 1) fun u g => ?_)
      exact ((ev_view g).two ((ev_id g).two (ev_num 0 1))).as fun _ ⟨_, _, e, a, _, _, e', b, d⟩ => by
        subst e e'; rw [d.1]; exact ⟨a, owners_zero, 0, b, by simp [owed]; omega⟩
    · have := Nat.mul_le_mul_left G.n (Nat.size_le.2 s)
      have : 2 ^ 96 + 2 ^ 93 + 2 ^ 16 ≤ 2 ^ 97 := by decide +kernel
      revert this; generalize 2 ^ 96 = x; generalize 2 ^ 93 = y; generalize 2 ^ 97 = z; intro
      have := Nat.mul_le_mul_left G.n (show 2 * wd G.n ≤ 514 by have := Nat.size_le.2 s; rw [wd_eq]; omega)
      rw [show wd 64 = 8 by decide +kernel]; nlinarith
  · have : Sized (.num (G.n % 2 ^ 256)) 257 := ⟨size_le_of_lt (Nat.mod_lt _ (by positivity))⟩
    exact Sized.out.trans (by decide +kernel)
abbrev sideCode : Code := .comp .fst (.comp .snd .fst)
theorem ev_left {a t : Val} : Ev E (pair (pair a (pair (num 0) v)) t) False (sized 2) sideCode 5 := ⟨num 0, _, rfl, ⟨by simp [code], by decide⟩, le_rfl⟩
theorem ev_right {a t : Val} : Ev E (pair (pair a (pair (num 1) v)) t) True (sized 2) sideCode 5 := ⟨num 1, _, rfl, ⟨by simp [code], by decide⟩, le_rfl⟩
abbrev callCode : Code := .comp .snd (.comp .snd .fst)
/-- A move leaves the safe as it is, and a call of the safe leaves the owners and renews the view. -/
abbrev hostCode : Code := .ite sideCode
  (.comp (.pair (.comp .fst .snd) (.pair (.comp viewCode (.comp .snd .snd)) (.pair (.comp .snd .snd) (.comp .snd (.comp .snd (.comp .snd .fst))))))
    (.pair .id (.comp (safeCode k) (.pair callCode (.pair (.pair (.comp .fst .snd) (.comp .fst (.comp .fst (.comp .snd .snd))))
      (.comp .snd (.comp .fst (.comp .snd .snd))))))))
  (.comp (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .fst (.comp .snd (.comp .snd .fst))) (.comp .snd .snd))))
    (.pair .id (.comp (pass_made k).code (.pair callCode (.comp .snd (.comp .snd .snd))))))
abbrev ansCode : Code := .ite sideCode
  (.comp (ask_made true).code (.pair (.pair (.comp .fst .snd) (.comp .fst (.comp .fst (.comp .snd .snd)))) (.comp .snd callCode)))
  (.comp (send_made k).code callCode)
theorem kept.mono {j'} (h : kept β j p z w) (e : j ≤ j') (l : j' ≤ 2 ^ 290) : kept β j' p z w := ⟨h.1, h.2.mono e le_rfl l⟩
theorem ex_safe {J : Port _ UniformCell.Ans} {q : OnCells (α × HiddenStore G × Memo)} {r : Rep α} {t : Val} {o : Owners G} {a' : Val}
    (h : Cost.Ex E δ J (pair v (pair (pair t.fst t.snd.fst.fst) t.snd.fst.snd)) q (Cost.both r (kept β j p)) (safeCode k) m) (g : owners n o t.snd.snd) :
    Cost.Ex E δ J (pair (pair a' (pair (num 1) v)) t) ((fun y => (y.1, y.2, o)) <$> q) (Cost.both r (state β n j (32 * big β * p + owed n o))) (hostCode k)
      (m + 200) := by
  refine ⟨Sim.test ev_right (fun i l _ => ?_) fun _ _ e => (e trivial).elim⟩
  refine (exMap (m := 100) (h.after (k := 25) rfl) fun y => ?_).out.mono fun _ _ _ e => ⟨e.1, by have := e.2; simp only at *; omega⟩
  have A : Ev E (pair (pair (pair a' (pair (num 1) v)) t) y.w) y.a (fun y w => r y.1 w) (.comp .fst .snd) 3 := ⟨_, _, rfl, y.ok.1, le_rfl⟩
  have B : Ev E (pair (pair (pair a' (pair (num 1) v)) t) y.w) y.a.2 (kept β j p) (.comp .snd .snd) 3 := ⟨_, _, rfl, y.ok.2, le_rfl⟩
  have C : Ev E (pair (pair (pair a' (pair (num 1) v)) t) y.w) o (owners n) (.comp .snd (.comp .snd (.comp .snd .fst))) 7 := ⟨_, _, rfl, g, le_rfl⟩
  exact ((A.two ((B.comp fun _ => ev_view).two (B.two C))).as fun _ ⟨_, _, e, a, _, _, e', b, _, _, e'', c, d⟩ => by
    subst e e' e''; exact ⟨a, b, d, p, c, le_rfl⟩).le (by omega)
theorem relayCert : RelayCert k := by
  refine ⟨⟨(first_made k).code, ansCode k, hostCode k, .fst⟩, ?_, fun E β π L δ _ φ N u hN α r b b' lb lb' => ?_⟩
  · simp only [Reduction.size, hostCode, safeCode, safeCodes, List.replicate, List.cons_append, List.nil_append]
    exact (add_le_add (add_le_add (add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  have := L.large
  have l₁ : 2 ^ 47 + 64 * β + φ.move + 2 * φ.ora ≤ (relayPrices.at π φ).move := by norm_num [relayPrices, MoulinMajority.Counted.Programs.Prices4.at, MoulinMajority.Counted.Programs.Price.at]; omega
  have l₂ : 2 ^ 45 + 152 * φ.sec ≤ (relayPrices.at π φ).show := by norm_num [relayPrices, MoulinMajority.Counted.Programs.Prices4.at, MoulinMajority.Counted.Programs.Price.at]
  have l₃ : 2 ^ 39 + 2 * φ.sec ≤ (relayPrices.at π φ).sec := by norm_num [relayPrices, MoulinMajority.Counted.Programs.Prices4.at, MoulinMajority.Counted.Programs.Price.at]
  have l₄ : 384 * big β + 2 ^ 34 + 8 * π + 2 * φ.ora ≤ (relayPrices.at π φ).ora := by norm_num [relayPrices, MoulinMajority.Counted.Programs.Prices4.at, MoulinMajority.Counted.Programs.Price.at, big]; omega
  have l₅ : 2 ^ 30 + 16 * β + φ.ora ≤ (relayPrices.at π φ).ora := by unfold big at l₄; omega
  refine ⟨state β (b / 2 ^ 38), ⟨fun _ w _ => ?_, ?_, ?_, fun _ _ a w s t _ h _ => ?_⟩, fun _ _ _ _ h => h.1⟩
  · refine (MoulinMajority.Counted.Programs.Sim.marks ((first_made k).spec E β π δ _ _ _ (b / 2 ^ 38) w).out).mono fun _ _ _ g => ⟨g.1.1, _, g.1.2, ?_⟩
    have := g.2; norm_num [MoulinMajority.Counted.Programs.Price.at] at *; omega
  · rintro j - (x | x) _ s t _ ho ⟨_, ⟨⟩, ⟨v, hv, rfl⟩, o⟩ hs
    · rcases x with (_ | _ | _ | _ | z | _ | _ | _) | _ | _ | _ <;> try cases ho
      refine MoulinMajority.Counted.Programs.Sim.marks (Sim.test ev_left
        (fun _ _ => False.elim) fun i l _ => ?_)
      exact (((send_made k).spec E β π φ _ b _ _ _ z v l₅ hv.1).after (k := 5) rfl).out.left (·, s) fun _ _ _ g =>
        ⟨g.1, rfl, by have := g.2; change _ ≤ (relayPrices.at π φ).ora; simp only at *; omega⟩
    · cases x <;> try cases ho
      rename_i y
      obtain ⟨h₁, -, p, h₂, -⟩ := hs
      refine MoulinMajority.Counted.Programs.Sim.marks (Sim.test ev_right
        (fun i l _ => ?_) fun _ _ e => (e trivial).elim)
      have K := (((ask_made true).spec G E 0 (2 ^ 15) φ.sec _ ⟨s.1.1, s.1.2⟩ y (pair t.fst t.snd.fst.fst) _ ⟨h₁, h₂.1⟩ hv.2 (by norm_num)).after
        (v := pair (pair v.fst (pair (num 1) v)) t) (c' := .pair (.pair (.comp .fst .snd) (.comp .fst (.comp .fst (.comp .snd .snd)))) (.comp .snd callCode))
        (k := 19) rfl).out.left (·, s.1) (P' := fun a (z : Val × ℕ) g => funReply y a.1 z.1 ∧ a.2 = s.1 ∧
          z.2 + g + 6 ≤ (relayPrices.at π φ).sec) fun _ _ _ g => ⟨by cases y <;> exact g.1, rfl, by have := g.2; simp only [lay, if_true] at *; omega⟩
      exact (sim_near (β := β) (f' := φ.ora) _ true K).left _ fun a _ _ g => ⟨g.1, by rw [g.2.1], by have := g.2.2; change _ ≤ (relayPrices.at π φ).sec; simp only; omega⟩
  · rintro j hj (x | x) _ s t c ho ⟨_, ⟨⟩, ⟨v, hv, rfl⟩, o⟩ ⟨h₁, h₂, p, h₃, h₄⟩
    all_goals have h₃' := h₃.mono (Nat.le_succ j) (by omega)
    · refine MoulinMajority.Counted.Programs.Sim.marks (Sim.test ev_left
        (fun _ _ => False.elim) fun i l _ => ?_)
      have K := (pass_made k).spec E β π δ φ _ b b' _ _ (side (cellPort β φ.sec φ.ora) true) x v s.2 _ lb
        (le_trans (by unfold leakBits; nlinarith) lb') l₁ l₅ hv o h₂
      exact ((K.right' _).right' _).map _ _ fun _ _ _ ⟨_, ⟨_, g, e⟩, e'⟩ => by
        subst e e'; exact ⟨g.1, _, ⟨h₁, g.2.1, p, h₃', le_rfl⟩, by have := g.2.2; simp only at *; omega⟩
    · have lb'' : leakBits β (j + 1) ≤ b' := le_trans (Nat.mul_le_mul_left _ (by omega)) lb'
      obtain ⟨p', n, l, K⟩ : ∃ p' n, n + 32 * big β * p' + 2 ^ 12 ≤ secFee (relayPrices.at π φ) x + 32 * big β * p ∧
          Cost.Ex E δ (near (heavy x) (if heavy x then 2 ^ 15 else big β + 2 ^ 13) (if heavy x then φ.sec else φ.ora))
            (pair v (pair (pair t.fst t.snd.fst.fst) t.snd.fst.snd)) (Stored.once k x s.1) (Cost.both (secReply b' x) (kept β (j + 1) p')) (safeCode k) n := by
        cases e : heavy x
        · refine ⟨p + 4, _, ?_, light_host k (z := ⟨s.1.1, s.1.2⟩) hv ⟨h₁, h₃.1⟩ h₃'.2 e h₃.2.room⟩
          rw [show secFee (relayPrices.at π φ) x = (relayPrices.at π φ).ora by cases x <;> first | rfl | cases e]
          simp only [Bool.false_eq_true, if_false]; nlinarith
        · exact heavy_host k (z := ⟨s.1.1, s.1.2⟩) (u := pair t.fst t.snd.fst.fst) hv ⟨h₁, h₃.1⟩ h₃'.2 e ho lb'' l₃ l₂
      have K' := (ex_lift (actPort (G := G) β φ b) (heavy x) (ex_safe k (a' := v.fst) K h₂) rfl rfl).out
      rw [via_map] at K'
      exact K'.mono fun _ _ _ g => ⟨g.1.1, _, g.1.2, by have := g.2; change _ ≤ secFee _ x + c; omega⟩
  · exact (MoulinMajority.Counted.Programs.Safe.passed (E := E) (δ := δ) (t := t) h).out.mono fun _ _ _ g => ⟨g.1, by have := g.2; omega⟩
end MoulinMajority.Adaptive.OnBytes.Code.Relay
