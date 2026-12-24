import MoulinHelped.Counted.Proof.Programs.SafeBase
import MoulinHelped.Counted.Proof.Programs.WireRefuse
import MoulinHelped.Counted.Proof.Programs.WireWave
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {X Y Z : Type} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' n β π : ℕ} {l : Link G} {s : Wires G}

abbrev moveCost : Poly := ⟨55 * 2 ^ 41 + 2 ^ 10, 23 * 2 ^ 12, 0, 41 * 2 ^ 9, 1, 0, 1863, 0⟩
abbrev replying : Poly := ⟨265 * 2 ^ 40 + 2 ^ 10, 63 * 2 ^ 10 + 2, 0, 45 * 2 ^ 10, 1, 513, 2566, 0⟩
abbrev args (c : Code) : Code := .comp c (.pair (.comp .snd .fst) .snd)
abbrev refusing : Poly := ⟨16 * 2 ^ 34 + 2 ^ 10, 2, 0, 320, 0, 156, 0, 0⟩
def costOf : ByteMove G → Poly | .refused .. => refusing | .reply .. => replying | _ => moveCost
def showOf (φ : Fees) : ByteMove G → ℕ | .start .. | .reply .. | .sign .. => φ.show | _ => 0
theorem moved {t y : ℕ} {x : ByteMove G} {P Q : Poly} [Lends E G k β π] {δ φ} {cs : List Code}
    (H : Wt E δ β φ w (wires k β j) (act k x) out (wires k β (j + 1)) c (P.at β π φ + y)) (hc : cs[t]? = some (args c)) (ht : t ≤ 14)
    (e : (P.add ⟨2 ^ 9, 0, 0, 0, 0, 0, 0, 0⟩).le Q) :
    Wt E δ β φ (pair (num t) w) (wires k β j) (act k x) out (wires k β (j + 1)) (Cost.pick (.comp .fst .fst) cs 0) (Q.at β π φ + y) := by
  have A : Wt E δ β φ (pair (num t) w) (wires k β j) (act k x) out (wires k β (j + 1)) (args c) (1 + (P.at β π φ + y) + 5) :=
    wFrom (y := ()) (r' := fun _ u => u = w) ⟨_, _, rfl, rfl, le_rfl⟩ fun u g => g ▸ H
  refine wLe (wPick (tag := .fst) rfl hc A) (le_trans ?_ (Nat.add_le_add_right (Poly.mono e) y))
  have : t.size ≤ 4 := Nat.size_le.2 (by omega)
  have := Nat.mul_le_mul (Nat.succ_le_succ ht) (show 1 + 3 * t.size + 8 ≤ 21 by omega)
  simp only [Poly.at, Poly.pure, Poly.add, Nat.add_zero, Nat.succ_eq_add_one] at *; omega
theorem moved₀ {t : ℕ} {x : ByteMove G} {P Q : Poly} [Lends E G k β π] {δ φ} {cs : List Code}
    (H : Wt E δ β φ w (wires k β j) (act k x) out (wires k β (j + 1)) c (P.at β π φ)) (hc : cs[t]? = some (args c)) (ht : t ≤ 14)
    (e : (P.add ⟨2 ^ 9, 0, 0, 0, 0, 0, 0, 0⟩).le Q) :
    Wt E δ β φ (pair (num t) w) (wires k β j) (act k x) out (wires k β (j + 1)) (Cost.pick (.comp .fst .fst) cs 0) (Q.at β π φ + 0) :=
  moved H hc ht e
variable (k)
def moveCode : Code := Cost.pick (.comp .fst .fst) [.id, .id, args (roster_moves k).code, args (outside_moves k).code, args (start_moves k).code,
  args (reply_moves k).code, args (stop_moves k).code, args (wave_moves k).code, args (hedge_moves k).code,
  .id, .id, .id, .id, .id, args (refused_moves k).code] 0
instance : Sized (moveCode k) (2 ^ 25) := ⟨by unfold moveCode; exact Sized.out.trans (by decide +kernel)⟩
variable {k}
theorem apart [Data X] [Data Y] {r : Cost.Rep Y} {x : X × Y} (g : ∀ {y u}, sized β y u → r y u) (h : sized β x w) : Cost.both (sized β) r x w :=
  have := Sub.out (r' := Cost.both (sized β) (sized β)) _ _ h; ⟨this.1, g this.2⟩
theorem all_moves [Lends E G k β π] {δ φ} (x : ByteMove G) (o : ¬ x.isOra) (h : (code x).size ≤ β) (hj : j < 2 ^ 290) :
    Wt E δ β φ (code x) (wires k β j) (act k x) out (wires k β (j + 1)) (moveCode k) ((costOf x).at β π φ + showOf φ x) := by
  cases x with
  | ora | fn => exact (o rfl).elim
  | committee ρ d =>
    exact moved₀ (t := 2) (Q := moveCost)
      ((roster_moves k).spec E β π δ φ j (ρ, d) _ (Sub.out (r := sized β) _ _ ⟨rfl, (le_pair h).2⟩) hj) rfl (by decide) (by decide +kernel)
  | outside a b c d e f g =>
    exact moved₀ (t := 3) (Q := moveCost)
      ((outside_moves k).spec E β π δ φ j (a, b, c, d, e, f, g) _ (apart (apart (apart (apart (apart (apart id))))) ⟨rfl, (le_pair h).2⟩) hj) rfl (by decide)
      (by decide +kernel)
  | start a d =>
    exact moved (t := 4) (y := φ.show) (Q := moveCost)
      ((start_moves k).spec E β π δ φ j (a, d) _ (Sub.out (r := sized β) _ _ ⟨rfl, (le_pair h).2⟩) hj) rfl (by decide) (by decide +kernel)
  | reply a d e =>
    exact moved (t := 5) (y := φ.show) (Q := replying)
      ((reply_moves k).spec E β π δ φ j (a, d, e) _ (apart (apart id) ⟨rfl, (le_pair h).2⟩) hj) rfl (by decide) (by decide +kernel)
  | abort a =>
    exact moved₀ (t := 6) (Q := moveCost)
      ((stop_moves k).spec E β π δ φ j a _ ⟨rfl, (le_pair h).2⟩ hj) rfl (by decide) (by decide +kernel)
  | sign a d =>
    exact moved (t := 7) (y := φ.show) (Q := moveCost)
      ((wave_moves k).spec E β π δ φ j (a, d) _ (Sub.out (r := sized β) _ _ ⟨rfl, (le_pair h).2⟩) hj) rfl (by decide) (by decide +kernel)
  | hedge a d =>
    exact moved₀ (t := 8) (Q := moveCost)
      ((hedge_moves k).spec E β π δ φ j (a, d) _ (Sub.out (r := sized β) _ _ ⟨rfl, (le_pair h).2⟩) hj) rfl (by decide) (by decide +kernel)
  | refused a d =>
    exact moved₀ (t := 14) (Q := refusing)
      ((refused_moves k).spec E β π δ φ j (a, d) _ (Sub.out (r := sized β) _ _ ⟨rfl, (le_pair h).2⟩) hj) rfl (by decide) (by decide +kernel)

abbrev closing : Code := .pair (.ite (.comp .fst .fst) (.pair (.num 1) (.comp .snd .fst)) (.num 0)) .snd
def ended (S : Cost.Rep (Wires G)) : Cost.Rep (Option Bytes × Wires G) := fun a w =>
  a.1.elim (w.fst.fst = num 0) (fun y => w.fst.fst = num 1 ∧ out y w.fst.snd) ∧ S a.2 w.snd
theorem ev_closing {S : Cost.Rep (Wires G)} (z : Held (ended S)) : Ev E z.w z.a (Cost.both (sized (2 ^ 38)) S) closing 20 := by
  obtain ⟨⟨_ | y, s⟩, w, h, h'⟩ := z
  · exact ⟨pair (num 0) w.snd, 7, by rw [run, run_else (c := .comp .fst .fst) (congrArg (fun u => Prog.ret (u, 3)) h) rfl]; rfl,
      ⟨⟨rfl, show 1 ≤ _ by decide⟩, h'⟩, by decide⟩
  · refine ⟨pair (pair (num 1) w.fst.snd) w.snd, 12, by rw [run, run_then (c := .comp .fst .fst) rfl (by rw [h.1]; nofun) rfl]; rfl,
      ⟨⟨congrArg (pair _) h.2.1, ?_⟩, h'⟩, by decide⟩
    have := h.2.2; change 2 + w.fst.snd.size + 1 ≤ _; omega
theorem cheaper {Q α γ : Type} {R : Q → Type} {δ} {U U' : Port Q R} {P : α → γ → ℕ → Prop} {p : Prog Q R α} {M : Cost.Run γ} (hc : U'.call = U.call)
    (hr : U'.reply = U.reply) (hf : ∀ x, U.fee x ≤ U'.fee x) (h : Sim δ U' P p M) (down : ∀ a y g g', g ≤ g' → P a y g' → P a y g) : Sim δ U P p M := by
  induction h with
  | ret h => exact .ret h
  | ask h _ ih =>
    rw [hc] at h
    exact .ask h fun r w e => (ih r w (by rw [hr]; exact e) fun a y g g' l => down a y _ _ (by omega)).mono
      fun a y g => down a y _ _ (Nat.add_le_add_left (hf _) g)
  | draw C b hC _ ih => exact .draw C b hC fun z u => ih z u fun a y g g' l => down a y _ _ (by omega)
  | alike h h' _ ih => exact .alike h h' (ih down)
theorem hosted [L : Lends E G k β π] {δ} {φ : Fees} (x : ByteMove G) (o : ¬ x.isOra) (h : (code x).size ≤ β) (hj : j < 2 ^ 290) {t : Val} (hS : wires k β j s t) :
    Cost.Ex E δ (atop E (vaultPort β φ)) (pair (code x) t) ((act k x s).via fun y => .ask (.inl y) .ret) (Cost.both (sized (2 ^ 38)) (wires k β (j + 1)))
           (.comp closing (moveCode k))
           (max (265 * 2 ^ 40 + 2 ^ 18 + 115200 * π + φ.move + φ.show + 513 * φ.sec + 2566 * φ.ora) (16 * 2 ^ 34 + 2 ^ 14 + 322 * π + 156 * φ.sec)) := by
  have A : Cost.Ex E δ (vaultPort β ⟨φ.move + 140, φ.show + 70, φ.sec + 70, φ.ora + 70⟩) (pair (code x) t) (act k x s) (ended (wires k β (j + 1))) (moveCode k) _ :=
    ⟨Sim.ofSteps ((all_moves x o h hj).out s t hS) fun o s y g u => ⟨⟨by cases o; exacts [u.1.1, u.1], u.2.1⟩, u.2.2⟩⟩
  refine Ex.mono ⟨Sim.below (U := vaultPort β φ)
    (U' := { vaultPort β φ with fee := fun y => (vaultPort β φ).fee y + 64 + 6 }) rfl rfl (fun _ => rfl) (cheaper
    (U' := vaultPort β ⟨φ.move + 140, φ.show + 70, φ.sec + 70, φ.ora + 70⟩) rfl rfl (fun y => by
    cases y with
    | sec z _ => cases z <;> exact le_rfl
    | _ => simp only [vaultPort, port]; first | omega | (split_ifs <;> omega)) (A.recode ev_closing).out
    fun _ _ _ _ l u => ⟨u.1, by have := u.2; omega⟩)⟩ (fun _ _ => id) ?_
  have := L.large.2.1
  cases x <;> simp only [costOf, showOf, Poly.at, Poly.pure] <;> omega
theorem blank_table [Data X] {r : Cost.Rep Y} {f : X → Option Y} (h : ∀ x, f x = none) : Ev E v f (table (maybe r)) (.num 0) 1 :=
  ⟨_, _, rfl, fun x => by rw [get_zero, h]; rfl, le_rfl⟩
variable (k)
theorem first_made : Made (2 ^ 10) fun g => ∀ E β π [Lends E G k β π] (pk : Party G → Bytes) w, hostKeys pk w →
    Ev E w (pk, ({ pk := pk } : Wires G)) (Cost.both hostKeys (wires k β 0)) g ((2 ^ 21 + π) * (G.n + 1)) := by
  apply Exists.intro; refine ⟨fun E β π L pk w h => ?_, ?_⟩
  · have A := (ev_id (E := E) h).load fun z => ev_id z.ok
    apply Ev.le
    · apply A.keep; intro u hu; have : Has _ _ u := ⟨hu⟩
      have T : Ev E (pair w u) (fun i => pk (k.host i)) _ _ _ := evTable (N := G.n) (r := sized (2 ^ 17)) (s := fun _ => sized (2 ^ 17)) (e₀ := ⟨rfl⟩)
        (h := fun i => evRead (f := pk) (x := k.host i.a) Ev.want (Ev.want (r := sized 257)))
      have B : Ev E (pair w u) (hostList k { pk := pk }) asSet _ _ :=
        (T.unload.as (e' := List.ofFn fun i => pk (k.host i)) fun _ g => many_spine g le_rfl).members
      refine evBoth (ev_id h).inRound ((evState (evBoth Ev.want (evBoth B (evBoth ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩ (c := .num 0) (m := 1)
        (evBoth (blank_table fun _ => rfl) (evBoth (blank_table fun _ => rfl) (evBoth (blank_table fun _ => rfl) (evBoth (Ev.blank (x := ([] : List Bytes)))
        (evBoth (blank_table fun _ => rfl) (evBoth (Ev.blank (x := ([] : List Bytes))) (evBoth (blank_table fun _ => rfl) (evBoth (blank_table fun _ => rfl)
        (evBoth ((evNil (r := any) (k := 0) (α := Unit)).as fun _ g => many_nil.2 (many_nil.1 g)) Ev.want))))))))))))).as fun _ u => ⟨u, le_rfl, nofun, le_rfl⟩)
    · have : G.n.size ≤ 256 := Nat.size_le.2 (by have := L.caps; omega)
      nlinarith [Nat.mul_le_mul_left G.n this]
  · exact Sized.out.trans (by decide +kernel)
theorem certified : Each k false (2 ^ 26) fun M E β π δ φ N u => ∀ (α : Type) (r : Cost.Rep α),
    CertTo' E δ M ByteMove.isOra N (wire k α) (realPort β ⟨max (265 * 2 ^ 40 + 2 ^ 18 + 115200 * π + φ.move + φ.show + 513 * φ.sec + 2566 * φ.ora)
      (16 * 2 ^ 34 + 2 ^ 14 + 322 * π + 156 * φ.sec), 0, 0, 0⟩) (atop E (vaultPort β φ))
      (fun j _ => wires k β j) hostKeys r hostKeys r ((2 ^ 21 + π) * (G.n + 1)) (fun _ => u + 16) fun _ => u := by
  refine ⟨⟨(first_made k).code, .id, .comp closing (moveCode k), .fst⟩, ?_, fun E β π _ δ _ φ N u hN α r => ?_⟩
  · have := Sized.out (c := (first_made k).code); have := Sized.out (c := .comp closing (moveCode k))
    simp only [Reduction.size, Code.size, Nat.size_one, Nat.size_zero] at *; omega
  · apply Safe.certTo (L := wire k α) (wires k β)
    · exact fun i w h => Ex.pure (h := (first_made k).spec E β π i w h)
    · exact fun x v s t o c => (c.2.1 o).elim
    swap; · exact fun a w s t h => Safe.passed h
    intro j hj x v s t o c hS
    obtain rfl : v = code x := Sum.inl.inj c.1
    have := hosted (k := k) (E := E) (δ := δ) (φ := φ) x o c.2.2 (hj.trans hN) hS
    cases x <;> first | exact (o rfl).elim | exact this
end MoulinHelped.Counted.Programs.Wire
