import Rime.Counted.Proof.KeyBox.Base
import Rime.Counted.Proof.Protocol.Party
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.KeyBox
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {δ : ℝ≥0∞} {v w a : Val} {α β : Type} {b j k lv m n n' : ℕ} {c c' : Code}

class Level (lv : ℕ) : Prop where out : lv = 3 ∨ lv = 10 ∨ lv = 13
instance : Level 3 := ⟨.inl rfl⟩
instance : Level 10 := ⟨.inr (.inl rfl)⟩
instance : Level 13 := ⟨.inr (.inr rfl)⟩
theorem Level.le [h : Level lv] : 3 ≤ lv := by rcases h.out with rfl | rfl | rfl <;> decide
def Level.code {P : Code → Prop} (h : Level lv → Made k P) : Code := if l : Level lv then (h l).code else .id
theorem Level.spec {P : Code → Prop} (h : Level lv → Made k P) [l : Level lv] : P (Level.code h) := by rw [Level.code, dif_pos l]; exact (h l).spec
instance {P : Code → Prop} {h : Level lv → Made k P} : Sized (Level.code h) (k + 1) :=
  ⟨by unfold Level.code; split_ifs with l; exacts [Sized.out.trans k.le_succ, k.succ_pos]⟩
def pick3 (lv a b c : ℕ) : ℕ := if lv = 3 then a else if lv = 10 then b else c
theorem pick3_eq (a b c : ℕ) : pick3 3 a b c = a ∧ pick3 10 a b c = b ∧ pick3 13 a b c = c := ⟨rfl, rfl, rfl⟩
def Served (lv : ℕ) : Keygen.Op x.T → Prop
  | .ek .. | .dec .. | .send .. | .take .. => lv ≠ 3 | .tries => lv = 3 | .showSi _ | .load .. | .name .. | .request .. => lv ≠ 13 | _ => True

variable {J : Port (Ora x.T ⊕ Cell x.G) (Below x.T)} {r : _root_.Cost.Rep α}
theorem ex_must {P : Prop} {p : Act x.T α} (h : Ev E v P (sized b) c n) (h' : P → _root_.Cost.Ex E δ J v p.run (maybe r) c' n') :
    _root_.Cost.Ex E δ J v (must P >>= fun _ => p).run (maybe r) (.ite c c' (.num 0)) (n + n' + 2) := by
  refine ⟨Sim.test h (fun m hm hP => ?_) fun m hm hP => ?_⟩
  · rw [must, if_pos hP]; exact (h' hP).out.mono fun _ _ _ g => ⟨g.1, by have := g.2; simp only; omega⟩
  · rw [must, if_neg hP]; exact .ret ⟨rfl, by simp only [Nat.size_zero]; omega⟩
instance (priority := 1100) {P : Prop} {p : Act x.T α} {S} [h : Ev E v P (sized b) c n] [h' : _root_.Cost.Ex E δ J v p.run S c' n'] [i : AsMaybe S r] :
    _root_.Cost.Ex E δ J v (must P >>= fun _ => p).run (maybe r) (.ite c c' (.num 0)) (n + n' + 2) := ex_must h fun _ => h'.mono i.out le_rfl
instance {o : Option α} {S} [h : Ev E v o S c n] : _root_.Cost.Ex E δ J v (got o).run S c n := Ex.pure
instance {p : Keygen.Low x.T α} [h : _root_.Cost.Ex E δ J v p r c n] : _root_.Cost.Ex E δ J v (up p).run (maybe r) (.pair (.num 1) c) (n + 3) :=
  ⟨h.out.maps some _ |>.mono (by rintro _ _ _ ⟨_, _, ⟨g, l⟩, rfl, rfl⟩; exact ⟨⟨rfl, g⟩, by simp only [Nat.size_one]; omega⟩)⟩
theorem ex_bind {q : Act x.T β} {p : β → Act x.T α} {r' : _root_.Cost.Rep β} (h : _root_.Cost.Ex E δ J v q.run (maybe r') c n)
    (h' : ∀ z : _root_.Cost.Held r', _root_.Cost.Ex E δ J (pair v z.w) (p z.a).run (maybe r) c' n') : _root_.Cost.Ex E δ J v (q >>= p).run (maybe r) (orFail c c') (n + n' + 11) :=
  Ex.optBind (h := h) (f := fun _ => maybe r) (h' := h')
theorem ex_got {o : Option β} {p : β → Act x.T α} {r' : _root_.Cost.Rep β} (h : Ev E v o (maybe r') c n)
    (h' : ∀ z : _root_.Cost.Held r', o = some z.a → _root_.Cost.Ex E δ J (pair v z.w) (p z.a).run (maybe r) c' n') :
    _root_.Cost.Ex E δ J v (got o >>= p).run (maybe r) (orFail c c') (n + n' + 11) := by
  have := Ex.optBind (δ := δ) (J := J) (m := got o) (k := p) (r := fun y u => r' y u ∧ o = some y) (T := maybe fun y u => r' y u ∧ o = some y) (c := c) (n := n) (f := fun _ => maybe r)
    (h := Ex.pure (h := h.as fun _ g => by cases o; exacts [g, ⟨g.1, g.2, rfl⟩])) (h' := fun z => h' ⟨z.a, z.w, z.ok.1⟩ z.ok.2)
  exact this

theorem place_made : Made 600 fun c => ∀ (α : Type) E (r : _root_.Cost.Rep α) (l : List α) (i : ℕ) y u w, many r 10 l u → i ≤ 10 → r y w →
    Ev E (pair (pair u (num i)) w) (l.set i y) (many r 10) c 3000 := by
  apply Exists.intro; refine ⟨fun α E r l i y u w h h' h'' => ?_, ?_⟩
  · have : Has (many r 10) l u := ⟨h⟩; have : Has (sized 5) i (num i) := ⟨rfl, ten h'⟩; have : Has r y w := ⟨h''⟩
    have A : Ev E (pair (pair u (num i)) w) (if i < l.length then l.take i ++ y :: l.drop (i + 1) else l) _ _ _ := inferInstance
    rw [← List.set_eq_take_append_cons_drop] at A
    exact A.mono (fun _ g => many.le g (by simpa using h.1)) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
class Place (i : ℕ) : Prop where out : ∀ E φ, Lends E x φ → i ≤ 10
instance {j : Party x.G} : Place (x := x) (slot (G := x.G) x.U x.dl j) := ⟨fun E _ _ => have := rowed E; List.idxOf_le_length.trans (sent_le ..)⟩
instance : Place (x := x) ((dealtBy (G := x.G) x.dl).idxOf x.U) := ⟨fun E _ _ => have := rowed E; List.idxOf_le_length.trans (led_le ..)⟩
instance [L : Lends E x φ] {l : List α} {i : ℕ} {y : α} {r' c'' n''} [p : Place (x := x) i] [h : Ev E v l (many r 10) c n] [h' : Ev E v i (sized b) c' n']
    [h'' : Ev E v y r' c'' n''] [u : _root_.Cost.Sub r' r] : Ev E v (l.set i y) (many r 10) (.comp place_made.code (.pair (.pair c c') c'')) (n + n' + 1 + n'' + 1 + 3000 + 1) :=
  ((h.two h').two h'').comp (by
    rintro _ ⟨_, _, rfl, ⟨_, _, rfl, e, rfl, -⟩, e'⟩; exact place_made.spec α E r l i y _ _ e (p.out E φ L) (u.out _ _ e'))
instance : Ev E v (0 : Key) key (word (List.replicate 32 0)) 258 := show Ev E v (0 : Fin 32 → Fin 256) (sized (8 * 32 + 2)) _ (8 * 32 + 2) from inferInstance
instance : Ev E v (0 : Dig) dig (word (List.replicate 64 0)) 514 := show Ev E v (0 : Fin 64 → Fin 256) (sized (8 * 64 + 2)) _ (8 * 64 + 2) from inferInstance
theorem zeros [_root_.Cost.Data α] [_root_.Cost.Data β] (n : ℕ) (y : α) (z : β) (e : code y = code z) : code (fun _ : Fin n => y) = code fun _ : Fin n => z := by
  rw [code_listed, code_listed, e]
end Rime.Counted.KeyBox
