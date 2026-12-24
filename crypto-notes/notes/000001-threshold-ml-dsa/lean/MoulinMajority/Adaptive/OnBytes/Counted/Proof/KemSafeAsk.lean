import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemSafeCalls
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.AnswerAim
/-! # The calls of the safe in the open -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open Relay (listOf block)
open scoped ENNReal
variable {G : Setup} {E : Library} {δ : ℝ≥0∞} {v : Val} {c : Code} {m β : ℕ} {φ : Fees}

theorem lookup_head {x : Bytes × ℕ × Bytes × Bytes} (t : Bytes) : ∀ {l : List (Bytes × ℕ × Bytes × Bytes)}, x ∈ l → (l.map (·.2.1)).Nodup →
    (l.map fun y => (((3, y.2.1, label "source", y.2.2.1) : Place), (Stated.head y.2.2.2, 0))).lookup (3, x.2.1, label "source", t) =
      if t = x.2.2.1 then some (.head x.2.2.2, 0) else none
  | y :: l, e, n => by
    rw [List.map_cons, List.nodup_cons] at n
    rw [List.map_cons, List.lookup_cons]
    rcases List.mem_cons.1 e with rfl | e
    · by_cases q : t = x.2.2.1
      · simp [q]
      · rw [if_neg q, show (_ == _) = false by simp [q], List.lookup_eq_none_iff.2 fun z o => ?_]
        obtain ⟨z, o', rfl⟩ := List.mem_map.1 o
        simpa using fun a => absurd (List.mem_map.2 ⟨z, o', a.symm⟩) n.1
    · rw [show (_ == _) = false by simpa using fun a => absurd (List.mem_map.2 ⟨x, e, a⟩) n.1, lookup_head t e n.2]
theorem known_head {s : Safe G} {x} (e : x ∈ s.opened) (n : (s.opened.map (·.2.1)).Nodup) (t : Bytes) :
    Stored.known (asStore s) {} (3, x.2.1, label "source", t) = if t = x.2.2.1 then some (.inr x.2.2.2) else none := by
  rw [Stored.known, show (asStore s).fixed.lookup _ = _ from lookup_head t e n]; split_ifs <;> rfl
theorem over_made : Made 2000 fun g => ∀ (G : Setup) E (s : Safe G) x t z u a w, Seen s u → x ∈ s.opened →
    sized (2 ^ 15) ((3, x.2.1, label "source", t) : Place) a → stream z w →
    Ev E (pair (pair u a) w) (if t = x.2.2.1 then headed z x.2.2.2 else z) stream g (2 ^ 34 + 2 ^ 17) := by
  apply Exists.intro; refine ⟨fun G E s x t z u a w h e ha hz => ?_, ?_⟩
  · have K := tget (E := E) (v := pair (pair u a) w) (((⟨_, 3, rfl, rfl, le_rfl⟩ : Ev E _ () (fun _ q => q = u) (.comp .fst .fst) 3)).place 4
      fun _ q => q ▸ h.1.2.2.2.2) (Ev.soFar ha)
    rw [known_head e h.2] at K
    refine ((Ev.caseOption (fun o : Option (Stream ⊕ Bytes) => o.elim z (Sum.elim id (headed z))) K (ev_snd hz) fun o =>
      Ev.caseSum (Sum.elim id (headed z)) (ev_snd o.ok) (fun o' => ev_snd o'.ok) fun o' =>
        (Ev.soFar hz).inRound.via (ev_snd o'.ok) ((Relay.lay_made true).spec E z o'.a)).as fun _ q => ?_).le (by simp only [if_true]; omega)
    split_ifs at q ⊢ <;> exact q
  · exact Sized.out.trans (by decide +kernel)
theorem g_made : Made 6500 fun g => ∀ (G : Setup) E β φ (s : Safe G) w y u, Seen s u → (code (Fun.g w y)).size ≤ 2 ^ 14 →
    Cost.Ex E 0 (low β G φ true) (pair u (code (Fun.g w y))) (s.ask (.g w y)) stream g (2 ^ 34 + 2 ^ 20 + φ.sec) := by
  refine ⟨.comp (.comp (.ite (.comp .fst (.comp .snd .fst)) (.comp over_made.code (.pair (.pair (.comp .fst (.comp .fst .fst))
    (.comp .snd (.comp .snd .fst))) .snd)) .snd) (.pair .id (.comp .ask (.pair (.num 1) (.pair (.num 1) .snd))))) (.pair .id Query.target_made.code),
    fun G E β φ s w y u h l => ?_, Sized.out.trans (by decide +kernel)⟩
  refine exLe (Relay.exKeep (m' := 2 ^ 34 + 2 ^ 18 + φ.sec) (Query.target_made.spec E G _ _ u _ _ h.1 l) fun a ha => ?_) (by omega)
  have call (x) (e : (low β G φ true).call x (.inl (pair (num 1) (pair (num 1) a)))) (f : (low β G φ true).fee x = φ.sec) :=
    asked (E := E) (δ := 0) (J := low β G φ true) (x := x) (v := pair (pair u (code (Fun.g w y))) a) (s := 2 ^ 15) (f := φ.sec) (y := ())
      (r := fun _ t => t = pair (num 1) (pair (num 1) a)) (c := .pair (.num 1) (.pair (.num 1) .snd)) (n := 7) ⟨_, _, rfl, rfl, le_rfl⟩
      fun _ q => q ▸ ⟨e, by have := ha.2; simp only [Val.size, Nat.size_one]; omega, f.le⟩
  have big := ha.2.trans (show 2 ^ 14 + 320 ≤ 2 ^ 15 by decide)
  rw [Stored.target, show (asStore s).opened.find? _ = _ from List.find?_map ..] at ha
  rw [Safe.ask]
  simp only [comp_def] at ha
  generalize e : s.opened.find? _ = o at ha ⊢
  rcases o with _ | x
  · obtain rfl : a = code (UniformCell.pub (.g w y)) := ha.1
    exact exLe (onAsk (m := 7) (call (.inr (.inl (.g w y))) ⟨_, rfl, rfl, big⟩ rfl) fun z => exRet ⟨_, _, run_else rfl rfl, z.ok, le_rfl⟩) (by omega)
  · obtain rfl : w = label "source" := by have := List.find?_some e; simp at this; exact this.1
    dsimp only [Option.map] at ha ⊢
    generalize y.drop (encode [x.1]).length = t at ha ⊢
    obtain rfl : a = code (UniformCell.own (3, x.2.1, label "source", t)) := ha.1
    refine exLe (onAsk (call (.inr (.inr (x.2.1, t))) ⟨_, rfl, rfl, big⟩ rfl) fun z => exRet (Ev.branch (p := True) (t := ()) (rt := fun _ q => q = num 1)
      ⟨_, 5, rfl, rfl, le_rfl⟩ (by simp) (fun _ => evAfter (k := 13) (over_made.spec G E s x t z.a u _ z.w h (List.mem_of_find?_eq_some e)
        ⟨rfl, (le_pair big).2⟩ z.ok) rfl) (m'' := 0) fun q => (q trivial).elim)) (by omega)
theorem prf_made : Made 400 fun g => ∀ (G : Setup) E β φ (s : Safe G) key w y u, (code (Fun.prf key w y)).size ≤ 2 ^ 14 →
    Cost.Ex E 0 (low β G φ true) (pair u (code (Fun.prf key w y))) (s.ask (.prf key w y)) stream g (2 ^ 17 + φ.sec) := by
  have : Sized (word (label "pair")) 138 := ⟨by decide +kernel⟩
  apply Exists.intro; refine ⟨fun G E β φ s key w y u l => ?_, ?_⟩
  · have pub := exPub (E := E) (δ := 0) (G := G) (β := β) (φ := φ) (z := true) (ev_snd (v := u) (r := sized (2 ^ 14)) ⟨rfl, l⟩) rfl (by norm_num)
    rw [Query.size_prf] at l
    have K : Ev E (pair u (code (Fun.prf key w y))) key (sized (2 ^ 14)) (.comp .fst (.comp .snd .snd)) 5 :=
      ⟨_, _, rfl, ⟨rfl, by change (code key).size ≤ _; omega⟩, le_rfl⟩
    have W : Ev E (pair u (code (Fun.prf key w y))) w (sized (2 ^ 14)) (.comp .fst (.comp .snd (.comp .snd .snd))) 7 :=
      ⟨_, _, rfl, ⟨rfl, by change (code w).size ≤ _; omega⟩, le_rfl⟩
    have Y : Ev E (pair u (code (Fun.prf key w y))) y (sized (2 ^ 14)) (.comp .snd (.comp .snd (.comp .snd .snd))) 7 :=
      ⟨_, _, rfl, ⟨rfl, by change (code y).size ≤ _; omega⟩, le_rfl⟩
    have := Query.ev_label (E := E) "pair" (v := pair u (code (Fun.prf key w y)))
    apply exLe
    · exact exIte (inferInstance : Ev E _ (w = label "pair") _ _ _) (fun _ => exRing (z := true) (x := .ask key y)
        (evPair (ev_num 1 2) (evPair (ev_num 1 2) (evPair K (evPair Y (ev_num 0 1))))) ⟨rfl, by simp only [long, if_true]; omega⟩ (by simp [code, Val.fst]))
        fun _ => pub
    · simp only [cond]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ask_made : Made 7000 fun g => ∀ (G : Setup) E β φ (s : Safe G) f u, Seen s u → (code f).size ≤ 2 ^ 14 →
    Cost.Ex E 0 (low β G φ true) (pair u (code f)) (s.ask f) (funReply f) g (2 ^ 34 + 2 ^ 21 + φ.sec) :=
  ⟨Cost.pick (.comp .fst .snd) [cellCode true 0 .snd, g_made.code, prf_made.code] 0, fun G E β φ s f u h l => by
    cases f with
    | hash y => exact exLe (Ex.pick (k := 0) (m := 3) rfl rfl (exPub (ev_snd (r := sized (2 ^ 14)) ⟨rfl, l⟩) rfl (by norm_num))) (by norm_num; omega)
    | g w y => exact exLe (Ex.pick (k := 1) (m := 3) rfl rfl (g_made.spec G E β φ s w y u h l)) (by norm_num; omega)
    | prf key w y => exact exLe (Ex.pick (k := 2) (m := 3) rfl rfl (prf_made.spec G E β φ s key w y u l)) (by norm_num [size_lit]; omega),
    Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
