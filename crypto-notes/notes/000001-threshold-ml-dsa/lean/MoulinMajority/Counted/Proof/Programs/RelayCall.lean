import MoulinMajority.Counted.Proof.Programs.RelayRep
import MoulinMajority.Counted.Proof.Programs.SafeBase
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace MoulinMajority.Counted.Programs.Relay
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Safe
open scoped ENNReal
variable {G : Setup} {α Q : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code}
  {a b b' b'' j n m m' m'' m₃ B f : ℕ} {t : Shelf G}

def front : _root_.Cost.Rep Stream := fun s w => ∀ j < 3, w.get (num j).path = code (s.read (64 * j) 64)
def flow : Bool → _root_.Cost.Rep Stream | true => stream | false => front
theorem flow_of {i : Bool} {s : Stream} (h : stream s w) : flow i s w := by cases i; exacts [fun j l => h.2 j (by omega), h]
def flows (i : Bool) : (x : Fun) → _root_.Cost.Rep x.Ans | .hash _ => sized (α := Dig) 520 | .g .. => flow i | .prf .. => flow i
def near (i : Bool) (D f : ℕ) : Port (Fun ⊕ Place) Even :=
  ⟨fun z u => u = .inl (pair (num 1) (code (i, z))) ∧ (code z).size ≤ D, fun | .inl x => flows i x | .inr _ => flow i, fun _ => f⟩
theorem sim_near {β f' : ℕ} {γ : Type} (U : Port Q R) (i : Bool) {P : α → γ → ℕ → Prop} {p : Sp α} {y : _root_.Cost.Run γ}
    (h : Sim δ (near i (if i then 2 ^ 15 else big β + 2 ^ 13) (if i then f else f')) P p y) :
    Sim δ (asking U (side (evenPort β f f') i)) P (p.via fun z => .ask (.inr z) .ret) y := by
  induction h with
  | ret h => exact .ret h
  | @ask _ x _ _ _ hc _ ih =>
    refine Sim.ask (J := asking U (side (evenPort β f f') i)) (x := Sum.inr x) ⟨_, hc.1, rfl, hc.2⟩ fun r w g => ih r w ?_
    cases i <;> rcases x with (_ | _ | _) | _ <;> first | exact g | exact g.2
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
variable {i : Bool} {D : ℕ}
abbrev evenCode (i : Bool) (c : Code) : Code := .comp .ask (.pair (.num 1) (.pair (.num (i.toNat % 2)) c))
theorem ex_even {z : Fun ⊕ Place} (h : Ev E v z (sized b) c m) (l : b ≤ D) :
    _root_.Cost.Ex E δ (near i D f) v (call z) ((near i D f).reply z) (evenCode i c) (m + b + f + 14) := by
  have e : i.toNat % 2 = i.toNat ∧ i.toNat ≤ 1 ∧ i.toNat.size ≤ 1 := by cases i <;> decide
  refine exLe (Safe.asked (s := b + 6) (f := f) ((h.tag (i.toNat % 2) (y := z) (r' := fun z u => u = code (i, z) ∧ (code z).size ≤ b)
    fun _ g => ⟨by rw [g.1, e.1]; rfl, g.1 ▸ g.2⟩).tag 1 (y := ()) (r' := fun _ u => u = pair (num 1) (code (i, z)) ∧ (code z).size ≤ b)
    fun _ g => ⟨by rw [g.1], g.2⟩) fun _ g => ⟨⟨congrArg _ g.1, g.2.trans l⟩, g.1 ▸ size_tag le_rfl (size_tag e.2.1 g.2), le_rfl⟩) ?_
  simp only [Nat.size_one, e.1]; omega
instance {s c} [h : Sized c s] : Sized (evenCode i c) (s + 8) := ⟨by have := h.out; cases i <;> simp [Code.size] <;> omega⟩
theorem ex_pub {x : Fun} (h : Ev E v x (sized b) c m) (l : b + 3 ≤ D) :
    _root_.Cost.Ex E δ (near i D f) v (Shelf.pub x) (flows i x) (evenCode i (.pair (.num 0) c)) (m + b + f + 20) :=
  exLe (ex_even (z := .inl x) (codeInl (h := h)) l) (by omega)
theorem ex_cell {x : Place} (h : Ev E v x (sized b) c m) (l : b + 3 ≤ D) :
    _root_.Cost.Ex E δ (near i D f) v (Shelf.cell x) (flow i) (evenCode i (.pair (.num 1) c)) (m + b + f + 20) :=
  exLe (ex_even (z := .inr x) (codeInr (h := h)) l) (by omega)
instance {y : Bytes} [h : WantCode E v ((0 : ℕ), y) b c m] : Ev E v (Fun.hash y) (sized b) c m := h.out.as fun _ => id
instance {x y : Bytes} [h : WantCode E v ((1 : ℕ), x, y) b c m] : Ev E v (Fun.g x y) (sized b) c m := h.out.as fun _ => id
instance {x y z : Bytes} [h : WantCode E v ((2 : ℕ), x, y, z) b c m] : Ev E v (Fun.prf x y z) (sized b) c m := h.out.as fun _ => id
theorem prf_made (i : Bool) : Made 200 fun g => ∀ E δ D f b (o : Fin 3) (e : ℕ ⊕ Bytes) (s : String) (y : Bytes) u₀ u₁ u₂ u₃, sized 3 o u₀ → secret e u₁ →
    sized 200 (label s) u₂ → sized b y u₃ → b + 800 ≤ D →
    _root_.Cost.Ex E δ (near i D f) (pair (pair (pair u₀ u₁) u₂) u₃) (Shelf.prfAt o e s y) (flow i) g (b + f + 2 ^ 10) := by
  apply Exists.intro; refine ⟨fun E δ D f b o e s y u₀ u₁ u₂ u₃ h₀ h₁ h₂ h₃ l => ?_, ?_⟩
  · unfold Shelf.prfAt; generalize label s = x at *
    have : Has _ o u₀ := ⟨h₀⟩; have : Has _ e u₁ := ⟨h₁⟩; have : Has _ x u₂ := ⟨h₂⟩; have : Has _ y u₃ := ⟨h₃⟩
    apply exLe
    · apply Ex.caseSum (fun e : ℕ ⊕ Bytes => e.elim (fun c => Shelf.cell (o, c, x, y)) fun b => Shelf.pub (.prf b x y)) inferInstance
      · exact fun z => ex_cell Ev.wantCode (by omega)
      · exact fun z => ex_pub inferInstance (by norm_num [wd_eq, size_lit]; omega)
    · norm_num [size_lit, wd_eq]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ex_prf {o : Fin 3} {e : ℕ ⊕ Bytes} {s : String} {y : Bytes} [Named s] (h : Ev E v e secret c m) (h' : Ev E v y (sized b) c' m')
    (l : b + 800 ≤ D) : _root_.Cost.Ex E δ (near i D f) v (Shelf.prfAt o e s y) (flow i)
      (.comp (prf_made i).code (.pair (.pair (.pair (.num o) c) (.comp label_made.code (named_made s).code)) c')) (m + m' + b + f + 2 ^ 12) :=
  exLe (Ex.from ((((show Ev E v o (sized 3) (.num o) 3 from have : o.val.size ≤ 2 := Nat.size_le.2 (by omega)
    ⟨_, _, rfl, ⟨rfl, Nat.succ_le_succ this⟩, Nat.succ_le_succ this⟩).two h).two (inferInstance : Ev E v (label s) _ _ _)).two h')
    fun _ ⟨_, _, e₃, ⟨_, _, e₂, ⟨_, _, e₁, g₀, g₁⟩, g₂⟩, g₃⟩ => e₃ ▸ e₂ ▸ e₁ ▸ (prf_made i).spec E δ D f b o e s y _ _ _ _ g₀ g₁ g₂ g₃ l) (by omega)
theorem ev_block {s : Stream} (l : ℕ) (h : Ev E v s front c m) (e : l < 3 := by decide) :
    Ev E v (s.read (64 * l) 64) (sized 514) (ap .get c (.num l)) (m + 11) :=
  have z : l.size ≤ 2 := Nat.size_le.2 (by omega)
  (h.op (k := 6) .get (ev_num l 3 (by omega)) fun u _ g g' => by
    rw [g'.1]; exact ⟨sized_pack.2 ⟨g l e, by rw [Byte.read_length]⟩, by change 2 * (l.size + 1) ≤ 6; omega⟩).le (by omega)
theorem reads_made : Made 600 fun g => ∀ E (s : Stream) w, front s w → Ev E w (s.read 0 192) (sized 1600) g (2 ^ 15) := by
  apply Exists.intro; refine ⟨fun E s w h => ?_, ?_⟩
  · have := ev_block (E := E) 0 (ev_id h); have := ev_block (E := E) 1 (ev_id h); have := ev_block (E := E) 2 (ev_id h)
    rw [show s.read 0 192 = s.read (64 * 0) 64 ++ (s.read (64 * 1) 64 ++ s.read (64 * 2) 64) from
      (Byte.read_add s 0 64 128).trans (congrArg _ (Byte.read_add s 64 64 64))]
    exact Ev.le evCode (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem half_made : Made 200 fun g => ∀ E (s : Stream) w, front s w → Ev E w (s.read 0 32) (sized 514) g (2 ^ 13) := by
  apply Exists.intro; refine ⟨fun E s w h => ?_, ?_⟩
  · have := ev_block (E := E) 0 (ev_id h)
    rw [show s.read 0 32 = (s.read (64 * 0) 64).take 32 by
      rw [show s.read (64 * 0) 64 = _ from Byte.read_add s 0 32 32, List.take_left' (Byte.read_length ..)]]
    exact Ev.le evCode (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem mix_made : Made 400 fun g => ∀ E (s t : Stream) u w, front s u → front t w → Ev E (pair u w) (xor64 s t) (sized 514) g (2 ^ 22) := by
  apply Exists.intro; refine ⟨fun E s t u w h h' => ?_, ?_⟩
  · have := ev_block (E := E) (v := pair u w) (c := .fst) (m := 1) 0 ⟨_, _, rfl, h, le_rfl⟩; have := ev_block (E := E) (v := u.pair w) 0 (ev_snd h')
    rw [Byte.xor_eq]
    exact Ev.le ((inferInstance : Ev E _ (integer (s.read (64 * 0) 64), integer (t.read (64 * 0) 64)) _ _ _).once
      (f := fun z => le 64 (Byte.xorBits z.1 z.2)) fun z => by unfold Byte.xorBits; infer_instance) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Relay
