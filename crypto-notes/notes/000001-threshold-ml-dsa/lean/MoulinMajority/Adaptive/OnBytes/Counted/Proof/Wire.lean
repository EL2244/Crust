import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WireRefuse
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WireWave
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Plan
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.WireFall
/-! # The certificate of the wire -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Adaptive.Code (capCode evCap)
variable {G : Setup} {k : Kit G} {E : Library} {X Y : Type} {v w : Val} {c : Code} {j m n β π : ℕ} {s : Wires G}

abbrev args (c : Code) : Code := .comp c (.pair (.comp .snd .fst) .snd)
theorem moved {t : ℕ} {p : W G X} {r S S'} {δ φ} {cs : List Code} (H : Wt E δ β φ w S p r S' c n) (hc : cs[t]? = some (args c)) (ht : t ≤ 15)
    (e : n + 2 ^ 9 ≤ m) : Wt E δ β φ (pair (num t) w) S p r S' (Cost.pick (.comp .fst .fst) cs 0) m := by
  have A : Wt E δ β φ (pair (num t) w) S p r S' (args c) (1 + n + 5) := wFrom (y := ()) (r' := fun _ u => u = w) ⟨_, _, rfl, rfl, le_rfl⟩ fun u g => g ▸ H
  have : t.size ≤ 4 := Nat.size_le.2 (by omega)
  have := Nat.mul_le_mul (Nat.succ_le_succ ht) (show 1 + 3 * t.size + 8 ≤ 21 by omega)
  exact wLe (wPick (tag := .fst) rfl hc A) (by simp only [Nat.succ_eq_add_one] at *; omega)
variable (k)
def moveCode : Code := Cost.pick (.comp .fst .fst) [.id, .id, args (roster_moves k).code, args (outside_moves k).code, args (start_moves k).code,
  args (reply_moves k).code, args (stop_moves k).code, args (wave_moves k).code, args (hedge_moves k).code,
  .id, .id, .id, .id, .id, args (refused_moves k).code, args (fall_made k).code] 0
instance : Sized (moveCode k) (2 ^ 25) := ⟨by unfold moveCode; exact Sized.out.trans (by decide +kernel)⟩
variable {k}
theorem apart [Data X] [Data Y] {r : Cost.Rep Y} {x : X × Y} (g : ∀ {y u}, sized β y u → r y u) (h : sized β x w) : Cost.both (sized β) r x w :=
  have := Sub.out (r' := Cost.both (sized β) (sized β)) _ _ h; ⟨this.1, g this.2⟩
abbrev closing : Code := .pair (.ite (.comp .fst .fst) (.pair (.num 1) (.comp .snd .fst)) (.num 0)) .snd
def result (r : Cost.Rep X) : Cost.Rep (Option X) := fun o w => o.elim (w = num 0) fun a => ∃ u, w = pair (num 1) u ∧ r a u
/-- A step of the wire, with its result as the adversary reads it. -/
theorem closed {δ φ} {p : W G X} {r S S'} {t : Val} (H : Wt E δ β φ v S p r S' c n) (hS : S s t) : Sim δ (vaultPort β φ φ.b)
    (fun a (y : Val × ℕ) g => result r a.1 y.1.fst ∧ S' a.2 y.1.snd ∧ y.2 + g + φ.pot a.2 ≤ n + 13 + φ.pot s) (p s) (run E (.comp closing c) (pair v t)) := by
  rw [← Sim.bind_ret (p s)]
  refine (MoulinMajority.Counted.Programs.Sim.ofSteps (H.out s t hS) (P' := fun a (y : Val × ℕ) g => a.1.elim (y.1.fst.fst = num 0)
    (fun x => y.1.fst.fst = num 1 ∧ r x y.1.fst.snd) ∧ S' a.2 y.1.snd ∧ y.2 + g + φ.pot a.2 ≤ n + φ.pot s)
    fun o s y g u => ⟨by cases o; exacts [u.1.1, u.1], u.2⟩).bind fun ⟨o, s'⟩ y g ⟨h1, h2, h3⟩ => ?_
  change Sim _ _ _ _ (Prog.bind (run E closing y.1) _)
  cases o
  · rw [run, run_else (c := .comp .fst .fst) (congrArg (fun u => Prog.ret (u, 3)) h1) rfl]
    exact .ret ⟨rfl, h2, by simp only [Nat.size_zero] at *; omega⟩
  · rw [run, run_then (c := .comp .fst .fst) rfl (by rw [h1.1]; nofun) rfl]
    exact .ret ⟨⟨_, rfl, h1.2⟩, h2, by simp only [Nat.size_one] at *; omega⟩
theorem beneath {Q : Type} {R : Q → Type} {δ} {U U' : Port Q R} {P : X → Y → ℕ → Prop} {p : Prog Q R X} {M : Cost.Run Y}
    (hc : U'.call = U.call) (hr : U'.reply = U.reply) (hf : ∀ x, U.fee x + 64 + 6 ≤ U'.fee x) (h : Sim δ U' P p M) :
    Sim δ (atop E U) (fun a y g => ∃ g', g ≤ g' ∧ P a y g') (p.via fun y => .ask (.inl y) .ret) M := by
  induction h with
  | ret h => exact .ret ⟨0, le_rfl, h⟩
  | ask h _ ih => rw [hc] at h; exact .ask h fun r w e => (ih r w (by rw [hr]; exact e)).mono fun _ _ _ ⟨_, u, q⟩ => ⟨_, Nat.add_le_add u (hf _), q⟩
  | draw C b hC _ ih => exact .draw C b hC fun z m => (ih z m).mono fun _ _ _ ⟨_, u, q⟩ => ⟨_, Nat.add_le_add_right u b, q⟩
  | alike h h' _ ih => exact .alike (by rw [Cost.via_serve, Cost.via_serve]; exact (h.serve_left _ _).bind_left _) h' ih
/-- The fees with the steps of a call, and the credit. -/
abbrev dues (π : ℕ) (φ : Fees) (b : ℕ) : Dues G := owed ⟨φ.move + 70, φ.show + 70, φ.sec + 70, φ.ora + 70⟩ b (2 ^ 32 + 8 * π) (φ.move + 70)
def fee (k : Kit G) (π : ℕ) (φ : Fees) : ℕ :=
  2 ^ 48 + 2 ^ 17 * π + φ.move + φ.show + 2 ^ 16 * φ.sec + 2 ^ 12 * φ.ora + Counted.width k * (2 ^ 19 + 8 * π)
theorem hosted [L : Lends E G k β π] {δ} {φ : Fees} {b : ℕ} (x : Counted.Call G) (o : ¬ x.isOra) (h : (code x).size ≤ β) (hj : j < 2 ^ 290) {t : Val}
    (hS : wires k β j s t) : Sim δ (vaultPort β (dues (G := G) π φ b) b) (fun a (y : Val × ℕ) g => (topPort β b 0).reply x a.1 y.1.fst ∧
      wires k β (j + 1) a.2 y.1.snd ∧ y.2 + g + (dues π φ b).pot a.2 ≤ fee k π φ + (dues π φ b).pot s)
      (x.read.serve (Wires.answer k) s) (run E (.comp closing (moveCode k)) (pair (code x) t)) := by
  have := L.large.2.1
  have acts {y : ByteMove G} (H : Wt E δ β (dues π φ b) (code x) (wires k β j) (act k y) out (wires k β (j + 1)) (moveCode k) (fee k π φ - 13)) :=
    (closed H hS).mono (P' := fun a y g => sized (2 ^ 38) a.1 y.1.fst ∧ wires k β (j + 1) a.2 y.1.snd ∧
      y.2 + g + (dues π φ b).pot a.2 ≤ fee k π φ + (dues π φ b).pot s) fun ⟨o, _⟩ _ _ ⟨u, u', e⟩ => ⟨by
        rcases o with _ | y
        · exact ⟨u, by rw [show _ = num 0 from u]; decide⟩
        · obtain ⟨_, e, g⟩ := u; have := g.2; rw [e]; exact ⟨congrArg (pair _) g.1, by change 2 + _ + 1 ≤ _; omega⟩,
        u', by simp only [fee, dues] at *; omega⟩
  cases x with
  | h | a | hash | g | prf => exact (o rfl).elim
  | fall i =>
    rw [Counted.Call.read, serve_map, serve_call]
    refine (closed (moved (t := 15) (m := fee k π φ - 13) ((fall_made k).spec E β π δ _ b j i hj) rfl le_rfl ?_) hS).left _
      fun ⟨o, _⟩ _ _ ⟨u, u', e⟩ => ⟨?_, u', by simp only [fee, dues] at *; omega⟩
    · simp only [fee, Nat.mul_add, mul_left_comm _ _ π]; omega
    rcases o with _ | y
    · exact ⟨u, by rw [show _ = num 0 from u]; exact le_add_left (by decide)⟩
    · obtain ⟨_, e, g⟩ := u; have := g.2; rw [e]; exact ⟨congrArg (pair _) g.1, by change 2 + _ + 1 ≤ _; omega⟩
  | committee ρ d =>
    exact serve_call .. ▸ acts (moved (t := 2) ((roster_moves k).spec E β π δ _ j (ρ, d) _ (Sub.out (r := sized β) _ _ ⟨rfl, (le_pair h).2⟩) hj) rfl (by decide)
      (by simp only [owed, fee, Poly.at, Poly.pure]; omega))
  | outside a b c d e f g =>
    exact serve_call .. ▸ acts (moved (t := 3) ((outside_moves k).spec E β π δ _ j (a, b, c, d, e, f, g) _
      (apart (apart (apart (apart (apart (apart id))))) ⟨rfl, (le_pair h).2⟩) hj) rfl (by decide)
      (by simp only [owed, fee, Poly.at, Poly.pure]; omega))
  | start a d =>
    exact serve_call .. ▸ acts (moved (t := 4) ((start_moves k).spec E β π δ _ j (a, d) _ (Sub.out (r := sized β) _ _ ⟨rfl, (le_pair h).2⟩) hj) rfl (by decide)
      (by simp only [owed, fee, Poly.at, Poly.pure]; omega))
  | reply a d e =>
    exact serve_call .. ▸ acts (moved (t := 5) ((reply_moves k).spec E β π δ _ j (a, d, e) _ (apart (apart id) ⟨rfl, (le_pair h).2⟩) hj) rfl (by decide)
      (by simp only [owed, fee, Poly.at, Poly.pure, Poly.add]; omega))
  | abort a =>
    exact serve_call .. ▸ acts (moved (t := 6) ((stop_moves k).spec E β π δ _ j a _ ⟨rfl, (le_pair h).2⟩ hj) rfl (by decide)
      (by simp only [owed, fee, Poly.at, Poly.pure]; omega))
  | sign a d =>
    exact serve_call .. ▸ acts (moved (t := 7) ((wave_moves k).spec E β π δ _ j (a, d) _ (Sub.out (r := sized β) _ _ ⟨rfl, (le_pair h).2⟩) hj) rfl (by decide)
      (by simp only [owed, fee, Poly.at, Poly.pure]; omega))
  | hedge a d =>
    exact serve_call .. ▸ acts (moved (t := 8) ((hedge_moves k).spec E β π δ _ j (a, d) _ (Sub.out (r := sized β) _ _ ⟨rfl, (le_pair h).2⟩) hj) rfl (by decide)
      (by simp only [owed, fee, Poly.at, Poly.pure]; omega))
  | refused a d =>
    exact serve_call .. ▸ acts (moved (t := 14) ((refused_moves k).spec E β π δ _ j (a, d) _ (Sub.out (r := sized β) _ _ ⟨rfl, (le_pair h).2⟩) hj) rfl (by decide)
      (by simp only [owed, fee, Poly.at, Poly.pure]; omega))
theorem blank_table [Data X] {r : Cost.Rep Y} {f : X → Option Y} (h : ∀ x, f x = none) : Ev E v f (table (maybe r)) (.num 0) 1 :=
  ⟨_, _, rfl, fun x => by rw [get_zero, h]; rfl, le_rfl⟩
instance [L : Lends E G k β π] : Ev E v G.n (upto G.n) (capCode G.n) 257 := (evCap (by have := L.caps; omega)).as fun _ u => u.2
theorem evBump {d : List Bytes} {y : Bytes} {t u : Val} (p : table cnt (fun y => d.count y) t) (q : sized (2 ^ 17) y u) (e : d.length < 2 ^ 256) :
    Ev E (pair (pair v t) u) () (fun _ => table cnt fun z => (d ++ [y]).count z)
      (ap .put (.comp .snd .fst) (.pair .snd (ap .add (ap .get (.comp .snd .fst) .snd) (.num 1)))) (2 ^ 19 + 2 ^ 10) := by
  have : Ev E (pair (pair v t) u) (d.count y) cnt _ _ := evRead (f := fun y => d.count y) (Ev.soFar p) (ev_snd q)
  have C : Ev E (pair (pair v t) u) (d.count y + 1) cnt _ _ := (Ev.wantCode (e := d.count y + 1)).as fun _ g =>
    ⟨g.1, g.1 ▸ Adaptive.Code.size_le_of_lt (by have := List.count_le_length (a := y) (l := d); omega)⟩
  apply Ev.le
  · exact (evPut (g := fun z => (d ++ [y]).count z) (Ev.soFar p) (ev_snd q) C fun z => by
      by_cases e : z = y; exacts [by simp [e], by simp [e, Ne.symm e]]).as fun _ => id
  · decide +kernel
variable (k)
theorem first_made : Made (2 ^ 10) fun g => ∀ E β π [Lends E G k β π] (pk : Party G → Bytes) w, hostKeys pk w →
    Ev E w (pk, ({ pk := pk } : Wires G)) (Cost.both hostKeys (wires k β 0)) g ((2 ^ 21 + π) * (G.n + 1)) := by
  apply Exists.intro; refine ⟨fun E β π L pk w h => ?_, ?_⟩
  · have A := (ev_id (E := E) h).load fun z => ev_id z.ok
    have := L.caps
    apply Ev.le
    · apply A.keep; intro u hu; have : Has _ _ u := ⟨hu⟩
      have T : Ev E (pair w u) (fun i => pk (k.host i)) _ _ _ := evTable (N := G.n) (r := sized (2 ^ 17)) (s := fun _ => sized (2 ^ 17)) (e₀ := ⟨rfl⟩)
        (h := fun i => evRead (f := pk) (x := k.host i.a) Ev.want (Ev.want (r := sized 257)))
      have B : Ev E (pair w u) (standing k pk ∅) (table cnt) _ _ :=
        (T.unload.as (e' := List.ofFn fun i => pk (k.host i)) fun _ g => many_spine g le_rfl).walk (fun d => table cnt fun y => d.count y)
          (evZero (r := table cnt) (x := fun _ : Bytes => 0)) (fun _ p => p.1) (fun d y _ e u t q p => evBump p q (by
            have := congrArg List.length e; simp at this; omega)) fun _ p y => by
          convert p y; beta_reduce; rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
            ((List.nodup_finRange _).filter _)]
          exact congrArg card (by ext; simp)
      refine evBoth (ev_id h).inRound ((evState (k := k) (β := β) (s := { pk := pk }) (evBoth Ev.want (evBoth B (evBoth ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩ (c := .num 0) (m := 1)
        (evBoth (blank_table fun _ => rfl) (evBoth (blank_table fun _ => rfl) (evBoth (blank_table fun _ => rfl) (evBoth (Ev.blank (x := ([] : List Bytes)))
        (evBoth (blank_table fun _ => rfl) (evBoth (Ev.blank (x := ([] : List Bytes))) (evBoth (blank_table fun _ => rfl) (evBoth (blank_table fun _ => rfl)
        (evBoth ((evNil (r := any) (k := 0) (α := Unit)).as fun _ g => many_nil.2 (many_nil.1 g))
        (evBoth (evEnd.as fun _ g i => by rw [g, get_zero]; exact ⟨by simp [code], by decide⟩)
        (evBoth (evEnd.as fun _ g i => by rw [g, get_zero]; exact many_nil.2 rfl) Ev.want))))))))))))))).as
        fun _ u => ⟨u, le_rfl, nofun, le_rfl, fun _ => by simp, nofun⟩)
    · have : G.n.size ≤ 256 := Nat.size_le.2 (by omega)
      nlinarith [Nat.mul_le_mul_left G.n this]
  · exact Sized.out.trans (by decide +kernel)
end Wire
open Finset Cost.Data Wire in
theorem wireCert {G} (k : Kit G) : WireCert k := by
  refine ⟨⟨(first_made k).code, .id, .comp closing (moveCode k), .fst⟩, ?_, fun E β π _ δ _ φ N u hN α r b =>
    ⟨fun j c s t => wires k β j s t ∧ (dues π φ b).pot s ≤ c, fun i w h => ?_, fun _ _ x v s t _ o c => (c.2.1 o).elim, fun j hj x v s t n o c hS => ?_,
      fun _ _ a w s t n h _ => .ret ⟨h, by simp only; omega⟩⟩⟩
  · have := Sized.out (c := (first_made k).code); have := Sized.out (c := .comp closing (moveCode k))
    simp only [Reduction.size, Code.size, Nat.size_one, Nat.size_zero] at *; omega
  · obtain ⟨t, m, e, u, g⟩ := ((first_made k).spec E β π i w h).out
    exact e ▸ .ret ⟨u.1, _, ⟨u.2, le_rfl⟩, by
      simp only [Dues.pot, owed, compl_empty, card_univ, Fintype.card_fin, List.map_nil, List.sum_nil, MoulinMajority.Counted.Programs.Price.at]; nlinarith⟩
  · obtain rfl : v = code x := Sum.inl.inj c.1
    refine (beneath (U := vaultPort β φ b) (U' := vaultPort β (dues π φ b) b) rfl rfl (fun y => ?_) (hosted x o c.2.2 (hj.trans hN) hS.1)).mono fun _ _ _ ⟨_, e, p, q, g⟩ =>
      ⟨p, _, ⟨q, le_rfl⟩, by have := hS.2; simp only [fee, topPort, MoulinMajority.Counted.Programs.Price.at, Nat.zero_mul, Nat.add_zero] at *; omega⟩
    cases y with
    | sec z _ => cases z <;> first | rfl | simp only [vaultPort, port, secFee, owed, Nat.mul_add, Nat.add_mul]; omega
    | fall => simp only [vaultPort, port, owed, Nat.mul_add, Nat.add_mul]; omega
    | _ => rfl
end MoulinMajority.Adaptive.OnBytes.Code
