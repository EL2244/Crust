import Cost.Proof.StepPick
import MoulinMajority.Counted.Proof.Coordinator.GateAct
import MoulinMajority.Counted.Proof.Coordinator.GateReply
import MoulinMajority.Counted.Proof.Coordinator.GateStart
import MoulinMajority.Counted.Proof.Coordinator.Plan
open Cost MoulinMajority.Approvals MoulinMajority.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs Function
open Cost.Data (code)
open MoulinMajority.Approvals (D Report File Grant Trace hashed holding certified ownRecord labelOf titleOf pass starting respond)
variable {G : Setup} {E : Library} {δ : ENNReal} {φ : Fees} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b j m n n' n'' s β π : ℕ}
  {S S' : Cost.Rep (Approvals.Hosts G)} {r : Cost.Rep X} {r' : Cost.Rep Y}
variable {k : Kit G} {s : Approvals.Hosts G} {t : Val}

theorem thenRun {Q : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R X} {P P' : X → Val × ℕ → ℕ → Prop} (h : Sim δ J P p (run E c v))
    (H : ∀ a y g, P a y g → ∃ w m, run E c' y.1 = pure (w, m) ∧ P' a (w, y.2 + m + 1) g) : Sim δ J P' p (run E (.comp c' c) v) := by
  rw [run, ← Sim.bind_ret p]
  refine h.bind fun a y g u => ?_
  obtain ⟨w, m, e, u⟩ := H a y g u
  change Sim _ _ _ _ (Prog.bind (run E c' y.1) _)
  rw [e]; exact .ret u
abbrev replyCode : Code := .pair (.ite (.comp .fst .fst) (.pair (.num 1) (.comp .snd .fst)) (.num 0)) .snd
theorem answered [Data X] {p : D G X} (h : Dt E δ β φ v S p (sized b) S' c n) (hS : S s t) :
    Sim δ (atop E (wiredPort β φ)) (fun y (z : Val × ℕ) g => sized (b + 3) y.1 z.1.fst ∧ S' y.2 z.1.snd ∧ z.2 + g ≤ n + 16)
      ((p s).via fun y => .ask (.inl y) .ret) (run E (.comp replyCode c) (pair v t)) := by
  refine Programs.Sim.below (U' := low β φ) rfl rfl (fun _ => rfl) (thenRun (Sim.ofSteps
    (P' := fun y z g => outcome any (sized b) (y.1.elim (.error ()) .ok) z.1.fst ∧ S' y.2 z.1.snd ∧ z.2 + g + 0 ≤ n + 0)
    (h.out s t hS) fun _ _ _ _ => id) ?_)
  rintro ⟨_ | a, s'⟩ y g ⟨h1, h2, h3⟩
  · have e : run E (.ite (.comp .fst .fst) (.pair (.num 1) (.comp .snd .fst)) (.num 0)) y.1 = pure (num 0, 3 + 1 + 1) :=
      run_else (congrArg (fun w => Prog.ret (w, 3)) h1.1) rfl
    exact ⟨pair (num 0) y.1.snd, 7, by rw [run, e]; rfl, ⟨rfl, by simp [Val.fst, Val.size]⟩, h2, by simp only; omega⟩
  · have e : run E (.ite (.comp .fst .fst) (.pair (.num 1) (.comp .snd .fst)) (.num 0)) y.1 = pure (pair (num 1) y.1.fst.snd, 3 + 6 + 1) :=
      run_then (x := y.1.fst.fst) rfl (by rw [h1.1]; simp) rfl
    exact ⟨pair (pair (num 1) y.1.fst.snd) y.1.snd, 12, by rw [run, e]; rfl,
      ⟨congrArg (pair (num 1)) h1.2.1, size_tag le_rfl h1.2.2⟩, h2, by simp only; omega⟩
theorem dUnit {p : D G Unit} (h : Dt E δ β φ v S p any S' c n) : Dt E δ β φ v S p (sized 5) S' (andThen c (tagged 1 (.num 0))) (n + 31) := by
  have := dMap (g := id) h fun z => evEmpty (r := sized 5) (x := id z.a) ⟨rfl, by decide⟩
  rwa [id_map] at this
abbrev onFields (c : Code) : Code := .comp c (.pair (.comp (.comp .snd .snd) .fst) .snd)
abbrev passCode : Code := askCode .id (.pair (.num 2) .snd)
variable (k)
def wordCodes : List Code := [onFields (key_moves k).code, onFields (approve_moves k).code, onFields (vouch_moves k).code,
  onFields (withdraw_moves k).code, onFields (hand_moves k).code, onFields (restart_moves k).code]
def moveCodes : List Code := [.id, .id, onFields (roster_moves k).code, passCode, onFields (starting_moves k).code,
  onFields (respond_moves k).code, onFields (stop_moves k).code, onFields (wave_moves k).code, passCode,
  .id, .id, .id, .id, .id, passCode]
abbrev byTag (cs : List Code) : Code := Cost.pick (.comp (.comp .fst .snd) .fst) cs 0
def hostCode : Code := .comp replyCode
  (Cost.pick (.comp .fst .fst) [.id, andThen (byTag (wordCodes k)) (tagged 1 (.num 0)), byTag (moveCodes k)] 0)
abbrev movePrice : Programs.Poly := ⟨9 * 2 ^ 40, 38912, 0, 544, 1, 0, 14, 0⟩
variable {k} [L : Lends E G k β π]
theorem dTag {p : D G X} {cs} (i : ℕ) (e : v.snd.fst = num i) (hc : cs[i]? = some c) (H : Dt E δ β φ v S p r S' c n) (l : i < 16 := by decide) :
    Dt E δ β φ v S p r S' (byTag cs) (n + 400) :=
  dLe (St.pick (m := 3) (congrArg (fun w => Prog.ret (w, 3)) e) hc H) (by
    have := Nat.size_le.2 (show i < 2 ^ 4 from l)
    have := Nat.mul_le_mul (show i + 1 ≤ 16 from l) (show 3 + 3 * i.size + 8 ≤ 23 by omega); omega)
theorem Moves.at {r : ℕ → Cost.Rep X} {f : X → D G Y} {P : Programs.Poly} {a} (H : Moves k a r (fun β j _ => stands k β j j) f r' P) (hj : j < 2 ^ 290)
    (x : X) (h : r β x v.snd.snd) (g : P.le movePrice := by decide +kernel) :
    Dt E δ β φ v (kept k β j) (f x) r' (kept k β (j + 1)) (onFields (Made.code H)) (movePrice.at β π φ + 8) :=
  dLe (H.call (c := .comp .snd .snd) (m := 3) hj ⟨_, _, rfl, h, le_rfl⟩ fun _ _ => id) (by have := Poly.mono (β := β) (π := π) (φ := φ) g; omega)
theorem fields_of [Data X] {x : X} {u : Val} (e : v.snd = pair u (code x)) (l : v.snd.size ≤ β) : sized β x v.snd.snd := by
  rw [e] at l ⊢; exact ⟨rfl, (le_pair l).2⟩
theorem word_step (hj : j < 2 ^ 290) (x : OperatorCall G) (h : sized β x v.snd) :
    Dt E δ β φ v (kept k β j) (x.answer k) any (kept k β (j + 1)) (byTag (wordCodes k)) (movePrice.at β π φ + 8 + 400) := by
  have e := congrArg Val.fst h.1
  cases x with
  | key a y => exact dTag 0 e rfl ((key_moves k).at hj (a, y) (fields_of h.1 h.2))
  | approve a f y => exact dTag 1 e rfl ((approve_moves k).at hj (a, f, y) (fields_of h.1 h.2))
  | vouch a y => exact dTag 2 e rfl ((vouch_moves k).at hj (a, y) (fields_of h.1 h.2))
  | withdraw a y => exact dTag 3 e rfl ((withdraw_moves k).at hj (a, y) (fields_of h.1 h.2))
  | reshare a i f y y' n => exact dTag 4 e rfl ((hand_moves k).at hj (a, i, f, y, y', n) (fields_of h.1 h.2))
  | restart a => exact dTag 5 e rfl ((restart_moves k).at hj a (fields_of h.1 h.2))
omit L in
theorem pass_step {x : ByteMove G} {f} (h : sized β x v.snd) (o : x.isOra = false)
    (hf : ∀ z w, realReply x z w → outcome any back ((f z).elim (.error ()) .ok) w) :
    Dt E δ β φ v (kept k β j) (Approvals.pass x f) back (kept k β (j + 1)) passCode (movePrice.at β π φ + 8) :=
  dLe (dTo (S₁ := stands k β j j) (S' := stands k β (j + 1) (j + 1)) (dMove (c := .snd) (n := 1) ⟨_, _, rfl, h, le_rfl⟩ o hf))
    (by simp only [Poly.at, Poly.pure]; omega)
theorem host_sim (hj : j < 2 ^ 290) (x : Approvals.Call G) (o : ¬ isOra x) {ψ : Fees} (h : (dutyPort β ψ).call x (.inl v))
    (hS : kept k β j s t) : Sim δ (atop E (wiredPort β φ)) (fun y (z : Val × ℕ) g => (dutyPort β ψ).reply x y.1 z.1.fst ∧
      kept k β (j + 1) y.2 z.1.snd ∧ z.2 + g ≤ movePrice.at β π φ + 600)
      ((Approvals.answer k x s).via fun y => .ask (.inl y) .ret) (run E (hostCode k) (pair v t)) := by
  obtain ⟨_, ⟨⟩, h, -⟩ := h
  rcases x with x | x
  · exact (answered (St.pick (tag := .fst) (m := 1) (congrArg (fun w => Prog.ret (w, 1)) h.1) rfl (dUnit (word_step hj x h.2))) hS).mono
      fun _ _ _ u => ⟨u.1, u.2.1, by have := u.2.2; simp only [Nat.size_one] at this; omega⟩
  have go {p : D G Bytes} (H : Dt E δ β φ v (kept k β j) p back (kept k β (j + 1)) (byTag (moveCodes k)) (movePrice.at β π φ + 8 + 400))
      (e : v.fst = num 2) := (answered (St.pick (cs := [.id, andThen (byTag (wordCodes k)) (tagged 1 (.num 0)), byTag (moveCodes k)])
        (tag := .fst) (m := 1) (congrArg (fun w => Prog.ret (w, 1)) e) rfl H) hS).mono (P' := fun y (z : Val × ℕ) g => sized (2 ^ 38) y.1 z.1.fst ∧
          kept k β (j + 1) y.2 z.1.snd ∧ z.2 + g ≤ movePrice.at β π φ + 600)
      fun _ _ _ u => ⟨u.1, u.2.1, by have := u.2.2; simp only [show Nat.size 2 = 2 by decide] at this; omega⟩
  obtain ⟨rfl, l⟩ := h
  cases x with
  | ora z => exact absurd rfl o
  | fn z => exact absurd rfl o
  | committee a y => exact go (dTag 2 rfl rfl ((roster_moves k).at hj (a, y) ⟨fields_of rfl l, l⟩)) rfl
  | outside a b c d e f g => exact go (dTag 3 rfl rfl (pass_step (x := .outside a b c d e f g) (f := id) ⟨rfl, l⟩ rfl fun _ _ => back_of)) rfl
  | start a y => exact go (dTag 4 rfl rfl ((starting_moves k).at hj (a, y) ⟨fields_of rfl l, l⟩)) rfl
  | reply a y y' => exact go (dTag 5 rfl rfl ((respond_moves k).at hj (a, y, y') ⟨fields_of rfl l, l⟩)) rfl
  | abort a => exact go (dTag 6 rfl rfl ((stop_moves k).at hj a ⟨fields_of rfl l, l⟩)) rfl
  | sign a y => exact go (dTag 7 rfl rfl ((wave_moves k).at hj (a, y) ⟨fields_of rfl l, l⟩)) rfl
  | hedge a y => exact go (dTag 8 rfl rfl (pass_step (x := .hedge a y) (f := id) ⟨rfl, l⟩ rfl fun _ _ => back_of)) rfl
  | refused a y => exact go (dTag 14 rfl rfl (pass_step (x := .refused a y) (f := id) ⟨rfl, l⟩ rfl fun _ _ => back_of)) rfl
omit L

abbrev emptyCode : Code := .pair (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.num 0)))))) (.num 0)
theorem kept_empty (pk) : kept k β 0 { pk := pk } (pair (tuple [num 0, num 0, num 0, num 0, num 0]) (num 0)) :=
  ⟨⟨_, _, _, _, _, rfl, many_nil.2 rfl, many_nil.2 rfl, many_nil.2 rfl, many_nil.2 rfl, many_nil.2 rfl⟩, ⟨fun _ => false, fun _ => 0,
    ⟨table_zero fun _ => table_zero fun _ => table_zero fun _ => table_zero fun _ => pile_nil,
      table_zero fun _ => table_zero fun _ => table_zero fun _ => table_zero fun _ => by simpa [tabParts, okays] using no_zero,
      table_zero fun _ => rfl, asSet_zero fun _ => List.not_mem_nil, ⟨rfl, by decide⟩, table_zero fun _ => rfl,
      table_zero fun _ => ⟨rfl, by decide⟩, table_zero fun _ => ⟨rfl, by decide⟩⟩, by simp [Lives]⟩, by simp [Grown]⟩
theorem plain_size (y : Vec 5 Fq) : Cost.both (sized 2) (sized (2 ^ 16)) (false, Win.shareModQ 0 y) (code (false, Win.shareModQ 0 y)) ∧
    (code (false, Win.shareModQ 0 y)).size ≤ 2 ^ 16 := by
  have a : (code y).size ≤ 1280 * 25 + 1 := (list_size (l := List.ofFn y) (b := 24) fun x _ =>
    (Small.out x).trans (by rw [wd_eq]; decide)).trans (by rw [List.length_ofFn])
  have b : (code (Win.shareModQ 0 y)).size ≤ 2 ^ 15 + 2 ^ 10 := by
    change Nat.size 3 + 1 + (Nat.size 0 + 1 + (code y).size + 1) + 1 ≤ _
    simp only [Nat.size_zero, show Nat.size 3 = 2 by decide]; omega
  exact ⟨⟨⟨rfl, show 1 ≤ 2 by decide⟩, rfl, b.trans (by decide)⟩, by change 1 + (code (Win.shareModQ 0 y)).size + 1 ≤ _; omega⟩
theorem plain_made : Made (2 ^ 16) fun c => ∀ E v, Ev E v (false, Win.shareModQ 0 0) (Cost.both (sized 2) (sized (2 ^ 16))) c (2 ^ 16) :=
  ⟨_, fun E v => ⟨_, _, run_quote E v _, plain_size 0⟩, (size_quote _).trans_le (plain_size 0).2⟩
abbrev toldCode : Code := .pair .fst (.pair (.ite (.comp .fst (.comp .fst .snd)) (.comp .snd (.comp .fst .snd)) plain_made.code) (.comp .snd .snd))
variable (k) in
abbrev lastCode : Code := .comp toldCode (.pair .fst (.comp (tested_does k).code (.pair (.comp .fst .fst) .snd)))
theorem last_sim [L : Lends E G k β π] {N N' : ℕ} {x : OnBytes.End G} (e : b + 2 ^ 20 ≤ β) (hj : j ≤ N') (h : ended b N x w)
    (hS : kept k β j s t) : Sim δ (atop E (wiredPort β φ)) (fun y (z : Val × ℕ) g => told (kept k) b β N N' y z.1 ∧
      z.2 + g ≤ (⟨55 * 2 ^ 31 + 2 ^ 17, 2752, 0, 0, 0, 0, 13, 0⟩ : Programs.Poly).at β π φ) ((gateBy k id).last x s) (run E (lastCode k) (pair w t)) := by
  have H := ((tested_does k).call (E := E) (δ := δ) (φ := φ) (S := stands k β j j) (x := x.1) (v := w) (c := .fst) (m := 1)
    ⟨_, _, rfl, sized_le (show b ≤ β - 2 ^ 20 by omega) h.1, le_rfl⟩).out s t hS
  refine Sim.left (Programs.Sim.below (U := wiredPort β φ) (U' := low β φ) rfl rfl (fun _ => rfl) (Sim.left (thenRun (E := E) (v := pair w t)
    (P' := fun r z g => told (kept k) b β N N' (x, r.1.getD (false, .shareModQ 0 0), r.2) z.1 ∧
      z.2 + g ≤ (⟨55 * 2 ^ 31 + 2 ^ 17, 2752, 0, 0, 0, 0, 13, 0⟩ : Programs.Poly).at β π φ)
    (c := .pair .fst (.comp (tested_does k).code (.pair (.comp .fst .fst) .snd))) ((Sim.ofSteps
    (P' := fun y z g => outcome any (Cost.both (sized 2) (sized β)) (y.1.elim (.error ()) .ok) z.1.fst ∧ kept k β j y.2 z.1.snd ∧
      z.2 + g + 0 ≤ _ + 0) H fun _ _ _ _ => id).right' _) ?_) (fun r => (x, r.1.getD (false, .shareModQ 0 0), r.2)) fun _ _ _ => id)) id fun _ _ _ => id
  rintro ⟨o, s'⟩ _ g ⟨y, ⟨h1, h2, h3⟩, rfl⟩
  have A : Ev E (pair w y.1) (o.getD (false, .shareModQ 0 0)) (Cost.both (sized 2) (sized β)) _ _ :=
    Ev.branch (p := o ≠ none) (t := ()) (rt := fun _ u => u = y.1.fst.fst) (c := .comp .fst (.comp .fst .snd)) ⟨_, 5, rfl, rfl, le_rfl⟩
      (fun _ q => by cases o <;> simp [q, h1.1]) (c' := .comp .snd (.comp .fst .snd)) (m' := 5)
      (fun q => by cases o; exacts [absurd rfl q, ⟨_, _, rfl, h1.2, le_rfl⟩])
      fun q => by rw [not_not.1 q]; exact (plain_made.spec E _).as fun _ u => ⟨u.1, sized_le (le_trans (by decide) L.large.1) u.2⟩
  obtain ⟨u, i, g1, g2, g3⟩ := A.out
  refine ⟨pair w (pair u y.1.snd), 1 + (i + 3 + 1) + 1, by change run E toldCode (pair w y.1) = _; rw [run, run, run, g1]; rfl, ⟨h, g2, j, hj, h2⟩, ?_⟩
  simp only [Poly.at, Poly.pure] at *; omega
end MoulinMajority.Counted.Cheaters.Gate
