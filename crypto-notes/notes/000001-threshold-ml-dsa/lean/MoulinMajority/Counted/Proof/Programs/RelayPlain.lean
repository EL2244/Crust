import MoulinMajority.Counted.Proof.Programs.ByteFew
import MoulinMajority.Counted.Proof.Programs.RelayCall
import MoulinMajority.Counted.Proof.Programs.RelayDraw
import MoulinMajority.Proof.LinkDeferTabs
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs.Relay
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Safe
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' : Code} {a b j n m m' m'' B : ℕ} {t : Shelf G}

def Big (B : ℕ) : Prop := 2 ^ 28 ≤ B ∧ B < 2 ^ 290
def Room (j : ℕ) (t : Shelf G) : Prop := t.ncts < j ∧ t.nkems < j ∧ t.npairs < j ∧ t.nnames < j
theorem ev_parts {l : List Bytes} (h : Ev E v l (strings B 8) c m) (g : Big B) :
    Ev E v (encode l) (sized (B + 2 ^ 12)) (.comp (encodeFew_made 3).code c) (m + 12 * B + 2 ^ 21) := Ev.encodeEight h (by have := g.2; omega)
theorem ev_entry {f : ℕ → Option (ℕ ⊕ Bytes)} {i : ℕ} (h : Ev E v f (table (maybe secret)) c m) (h' : Ev E v i (sized 301) c' m') :
    Ev E v ((f i).getD (.inr [])) secret (onSome (ap .get c c') (.pair (.num 1) (.num 1)) .snd) (m + m' + 620) :=
  have : Source v f := ⟨⟩
  (Ev.caseOption (fun o : Option (ℕ ⊕ Bytes) => o.getD (.inr [])) (inferInstance : Ev E v (f i) _ _ _)
    (c' := .pair (.num 1) (.num 1)) (m' := 5) ⟨_, _, rfl, ⟨rfl, sized_pack.2 ⟨rfl, by decide⟩⟩, by decide⟩ fun z => ev_snd z.ok).le (by omega)
theorem ev_hid {x : ℕ} (h : Ev E v x hid c m) : Ev E v (Sum.inl x : ℕ ⊕ Bytes) secret (.pair (.num 0) c) (m + 3) :=
  (h.tag 0 fun _ u => ⟨rfl, u⟩).le (by simp; omega)
theorem ev_open {x : Bytes} (h : Ev E v x (sized 520) c m) : Ev E v (Sum.inr x : ℕ ⊕ Bytes) secret (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ u => ⟨rfl, u⟩).le (by simp; omega)
theorem ev_both {β : Type} {x : α} {y : β} {r r'} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') :
    Ev E v (x, y) (_root_.Cost.both r r') (.pair c c') (m + m' + 1) := inferInstance
theorem exKeep {Q β : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R β} {x : α} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} (h : Ev E v x r c m)
    (h' : ∀ u, r x u → _root_.Cost.Ex E δ J (pair v u) p r' c' m') : _root_.Cost.Ex E δ J v p r' (.comp c' (.pair .id c)) (1 + m + 1 + m' + 1) :=
  Ex.from ((ev_id (r := fun (_ : Unit) u => u = v) (x := ()) rfl).two h) fun _ ⟨_, u, e, e', g⟩ => e ▸ e' ▸ h' u g
theorem ev_first {s : Stream} (h : Ev E v s front c m) : Ev E v (s.read 0 64) (sized 520) (ap .get c (.num 0)) (m + 11) :=
  (ev_block 0 h).as fun _ => sized_le (by decide)
theorem ev_half {s : Stream} (h : Ev E v s front c m) : Ev E v (s.read 0 32) (sized 514) (.comp half_made.code c) (m + 2 ^ 13 + 1) :=
  h.comp (half_made.spec E s)
section
variable {Q β γ : Type} {R : Q → Type} {J : Port Q R} {r : _root_.Cost.Rep α} {s : _root_.Cost.Rep γ} {r' : _root_.Cost.Rep β}
theorem exSum {o : α ⊕ γ} {f : α → Prog Q R β} {g : γ → Prog Q R β} (h : Ev E v o (either r s) c m)
    (h' : ∀ z : Held r, _root_.Cost.Ex E δ J (pair v z.w) (f z.a) r' c' m') (h'' : ∀ z : Held s, _root_.Cost.Ex E δ J (pair v z.w) (g z.a) r' c'' m'') :
    _root_.Cost.Ex E δ J v (o.elim f g) r' (onTag c c' c'') (m + max m' m'' + 13) := Ex.caseSum (Sum.elim f g) h h' h''
theorem exOpt {o : Option α} {p : Prog Q R β} {f : α → Prog Q R β} (h : Ev E v o (maybe r) c m)
    (h' : _root_.Cost.Ex E δ J v p r' c' m') (h'' : ∀ z : Held r, _root_.Cost.Ex E δ J (pair v z.w) (f z.a) r' c'' m'') :
    _root_.Cost.Ex E δ J v (o.elim p f) r' (orElse c c'' c') (m + max m' m'' + 11) := Ex.caseOption (fun o => o.elim p f) h h' h''
end
theorem tail_made : Made 1200 fun g => ∀ E (y : List Bytes) (l x : ℕ) u w z, sized (2 ^ 12) y u → upto 8 l w → sized 45 x z →
    Ev E (pair (pair u w) z) (encode (y ++ [le l x])) (sized 24800) g (2 ^ 32 + 2 ^ 20) := by
  apply Exists.intro; refine ⟨fun E y l x u w z h h' h'' => ?_, ?_⟩
  · have : Has _ y u := ⟨h⟩; have : Has _ l w := ⟨h'⟩; have : Has _ x z := ⟨h''⟩
    have := ev_encode (E := E) (v := pair (pair u w) z) (y := y) inferInstance
    rw [Linking.Defer.encode_append]
    exact Ev.le evCode (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_tail {y : List Bytes} {x : ℕ} (l : ℕ) (h : Ev E v y (sized (2 ^ 12)) c m) (h' : Ev E v x (sized 45) c' m') (e : l ≤ 8 := by decide) :
    Ev E v (encode (y ++ [le l x])) (sized 24800) (.comp tail_made.code (.pair (.pair c (.num l)) c')) (m + m' + 2 ^ 33) :=
  (((h.two (show Ev E v l (upto 8) (.num l) 5 from ⟨_, _, rfl, ⟨rfl, e⟩, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩)).two h').comp
    fun _ ⟨_, _, e₂, ⟨_, _, e₁, g₀, g₁⟩, g₂⟩ => e₂ ▸ e₁ ▸ tail_made.spec E y l x _ _ _ g₀ g₁ g₂).le (by omega)
end MoulinMajority.Counted.Programs.Relay
