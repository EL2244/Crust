-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.WireTask`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.SeatAsk
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WirePut
import MoulinMajority.Counted.Proof.Programs.WireLong
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Adaptive.Code (keyed point_le set_size task_of_ok)
export MoulinMajority.Counted.Programs (ev_short ev_upto form pack_made short size_le_of_lt strings)
namespace Byte
export MoulinMajority.Byte (pack_len)
end Byte
namespace Wire
export MoulinMajority.Counted.Programs.Wire (cells_made)
end Wire
end MoulinMajority.Adaptive.OnBytes.Code
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b i m m' m'' β π : ℕ} {s : Wires G} {j : Party G}

theorem packed_made : Made 2000 fun g => ∀ E (f : Vec 6 Fq) w, vec 6 f w →
    Ev E w (pack [(true, 1536)] (ofQ (nth f))) (sized (2 ^ 16)) g (2 ^ 41 + 2 ^ 20) :=
  ⟨_, fun E f w h => by
    have : Has _ f w := ⟨h⟩
    have : Blank (sized (wd q) : Cost.Rep Fq) 0 := ⟨rfl, by decide +kernel⟩
    have A : Ev E w (ofQ (nth f)) (short 1536) _ _ := ev_short (ev_upto (by decide)) (by decide)
      (fun i _ => evBoth (x := (0 : Moulin.Fp)) (y := nth f i.a) (Ev.within Ev.wantCode (by decide)) (Ev.within Ev.wantCode (by decide +kernel)))
      fun i e => by simp [ofQ, nth, show ¬ i < 6 * 256 by omega]
    have B : Ev E w [(true, 1536)] form (.pair (.pair (.num 1) (.num 1536)) (.num 0)) 20 :=
      ⟨_, _, rfl, ⟨many.le (many.cons (k := 0) ⟨⟨rfl, by decide⟩, rfl, by decide⟩ (many_nil.2 rfl)) (by decide), Fact.out⟩, by decide +kernel⟩
    exact (evShort ((B.two A).comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ pack_made.spec E _ _ u w g g'.1.1) (by rw [Byte.pack_len]; decide)).le
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem evPacked {f : Vec 6 Fq} (h : Ev E v f (vec 6) c m) : Ev E v (pack [(true, 1536)] (ofQ (nth f))) (sized (2 ^ 16))
    (.comp packed_made.code c) (m + (2 ^ 41 + 2 ^ 20) + 1) := h.comp (packed_made.spec E f)
theorem mat_made : Made 400 fun g => ∀ E a (A : Mat) w, sized a A w → Ev E w A mat g (2 ^ 21) :=
  ⟨_, fun E a A w h => Ev.le (by
    have one (y : Fq) : sized (wd q) y (code y) := ⟨rfl, Small.out y⟩
    have hA : Ev E w A _ .id 1 := ⟨_, _, rfl, h.1 ▸ listed_code (listed_code (listed_code one)) A, le_rfl⟩
    exact hA.load fun _ => Ev.load inferInstance fun _ => Ev.load inferInstance fun _ => inferInstance) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem image_made : Made 2000 fun g => ∀ E (x : Mat × Vec 6 Fq) w, Cost.both (sized (2 ^ 18)) (vec 6) x w →
    Ev E w (Mat.app x.1 fun n => (ofQ (nth x.2) n).2) (vec 6) g (2 ^ 33) :=
  ⟨_, fun E x w h => by
    have : Has _ x w := ⟨h⟩
    have : Blank (sized (wd q) : Cost.Rep Fq) 0 := ⟨rfl, by decide +kernel⟩
    have A := (Ev.want (E := E) (v := w) (e := x.1) (r := sized (2 ^ 18))).comp (mat_made.spec E _ _)
    have B : Ev E w (fun n : Fin (5 * 256) => (ofQ (nth x.2) n).2) (vec 5) _ _ := Ev.want (e := fun n : Fin (5 * 256) => nth x.2 n.val)
    exact Ev.le Ev.want (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable (k)
theorem keyHash_does : Does k (2 ^ 14) (fun _ => record) (keyHash (G := G)) (fun _ _ => dig) ⟨33 * 2 ^ 37, 16, 0, 0, 0, 0, 3, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply wLe
    · unfold keyHash; apply wNext (wMatrix Ev.want (bitsBig E (by decide +kernel))); intro A
      apply wOnce (r' := vec 6) (x := x.t) (fun T => Hash "image" [pack [(true, 1536)] (ofQ (nth (Mat.app A.a fun n => (ofQ (nth T) n).2)))] >>=
        fun y => Hash "key" [List.ofFn x.rho, pack [(true, 1536)] (ofQ (nth T)), y]) Ev.want
      intro T _; apply wNext
      · have : Ev E (pair (pair w A.w) T.w) (Mat.app A.a fun n => (ofQ (nth T.a) n).2) (vec 6) _ _ :=
          Ev.want.comp (image_made.spec E (A.a, T.a))
        have := evPacked this
        exact wHashes (bitsBig E (by decide +kernel))
      intro y
      have := evPacked (E := E) (v := pair (pair (pair w A.w) T.w) y.w) (f := T.a) Ev.want
      exact wHashes (bitsBig E (by decide +kernel))
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

def chosen (ρ : ℕ) (y : Bytes) : Finset (Party G) := (G.members ρ).filter fun i => y.tail.contains (.ofNat 256 (G.point i))
theorem chosen_makes : Makes k (2 ^ 13) (fun β => Cost.both (sized (α := ℕ) β) (sized (α := Bytes) β)) (fun x => chosen (G := G) x.1 x.2)
    (fun _ _ => seatSet) ⟨17 * 2 ^ 16, 33 * 2 ^ 11, 0, 257, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have A := (((Ev.want (E := E) (v := w) (e := x.2.drop 1) (r := sized β)).comp fun u => cells_made.spec E β _ u L.large.2.2).as
      (r' := many (sized 9) β) fun _ g => g.1).members
    have e : chosen (G := G) x.1 x.2 = (G.members x.1).filter fun i => G.point i ∈ (x.2.drop 1).map (·.val) := by
      refine filter_congr fun i _ => ?_
      have := point_le i
      simp only [List.drop_one, List.contains_iff_mem, List.mem_map]
      exact ⟨fun g => ⟨_, g, Nat.mod_eq_of_lt (by omega)⟩, fun ⟨y, g, e⟩ => by rw [← e]; simpa using g⟩
    apply Ev.le
    · beta_reduce; rw [e]; apply A.keep; intro u hu; have : Has _ _ u := ⟨hu⟩
      exact Ev.want
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable {k}
def heldOf (s : Wires G) (j : Party G) (S : Finset (Party G)) (name : Bytes) (ρ : ℕ) : Option (KeyInfo × (Party G → ℕ)) :=
  if j ∈ S then recsOf s.stored (name, ρ, j) else recsAt s.stored (name, ρ)
theorem held_eq (S : Finset (Party G)) (name : Bytes) (ρ : ℕ) :
    (s.stored.find? fun y => y.2.1 = name ∧ y.2.2.1.committee = ρ ∧ (j ∈ S → y.1 = j)).map (·.2.2) = heldOf s j S name ρ := by
  unfold heldOf recsOf recsAt; split_ifs with e <;> simp [e]
def points (S : Finset (Party G)) : List ℕ := (S.sort (· ≤ ·)).map fun i => G.point i
def named' (s : Wires G) (j : Party G) (p : List Bytes) (ρ : ℕ) (S : Finset (Party G)) : W G (Task G × (Party G → ℕ)) :=
  if ((p.getD 1 []).getD 0 0).val = 1 ∧ p.length = 6 then
    need' (((p.getD 2 []).getD 0 0).val = 0 ∧ p.getD 5 [] = [] ∧ S = G.members ρ ∧ p.getD 4 [] = counted (points S)) >>= fun _ => pure (.keygen ρ, 0)
  else if ((p.getD 1 []).getD 0 0).val = 2 ∧ p.length = 7 then (heldOf s j S (p.getD 5 []) ρ).elim failure fun x =>
    keyHash x.1 >>= fun h => need' (p.getD 4 [] = counted (points S) ∧ p.getD 6 [] = h) >>= fun _ =>
      pure (.batch S x.1 ⟨((p.getD 2 []).getD 0 0).val, 0, 0⟩, x.2)
  else if ((p.getD 1 []).getD 0 0).val = 4 ∧ p.length = 8 ∧ (p.getD 6 []).length = 2 then (heldOf s j S (p.getD 5 []) ρ).elim failure fun x =>
    keyHash x.1 >>= fun h => need' (¬ ((p.getD 6 []).getD 0 0).val = 0 ∧ p.getD 4 [] = counted (points S) ∧ p.getD 7 [] = h) >>= fun _ =>
      pure (.batch S x.1 ⟨((p.getD 2 []).getD 0 0).val, ((p.getD 6 []).getD 0 0).val, ((p.getD 6 []).getD 1 0).val⟩, x.2)
  else if ((p.getD 1 []).getD 0 0).val = 3 ∧ p.length = 8 then (heldOf s j S (p.getD 5 []) ρ).elim failure fun x =>
    (homes s.committees (p.getD 6 [])).elim failure fun ρ' => keyHash x.1 >>= fun h =>
      need' (((p.getD 2 []).getD 0 0).val = 0 ∧ p.getD 4 [] = le 1 #S ++ ((points S).flatMap fun n => le 2 n) ∧ p.getD 7 [] = h) >>= fun _ =>
      pure (.reshare S x.1 ρ', if j ∈ S then x.2 else 0)
  else failure
theorem evDraft [L : Lends E G k β π] {t : Task G} (h : Ev E v t (fun t w => w = code t) c m) (e : (code t).size ≤ β + 2 ^ 17) (g : keyed t) :
    Ev E v t (draft β) c m := h.as fun _ u => ⟨⟨u, u ▸ e⟩, fun ok => u ▸ task_of_ok ok g⟩
instance {r : Cost.Rep ℕ} [Blank r 0] : Ev E v (0 : Party G → ℕ) (table r) (.num 0) 1 := Ev.blank
instance {z} [h : Ev E v s (held k β) c m] [h' : Ev E v z (sized b) c' m'] : Ev E v (homes s.committees z) (maybe (sized β))
    (ap .get (.comp (placeCode 7) c) c') (m + 16 + m' + 1 + 2 * b + 1) := evRead inferInstance h'
instance {z} [h : Ev E v s (held k β) c m] [h' : Ev E v z (sized b) c' m'] : Ev E v (datas s.committees z) (maybe (sized β))
    (ap .get (.comp (placeCode 5) c) c') (m + 12 + m' + 1 + 2 * b + 1) := evRead inferInstance h'
instance {z} [h : Ev E v s (held k β) c m] [h' : Ev E v z (sized b) c' m'] : Ev E v (recsAt s.stored z) (maybe stored)
    (ap .get (.comp (placeCode 9) c) c') (m + 20 + m' + 1 + 2 * b + 1) := evRead inferInstance h'
instance {z} [h : Ev E v s (held k β) c m] [h' : Ev E v z (sized b) c' m'] : Ev E v (recsOf s.stored z) (maybe stored)
    (ap .get (.comp (placeCode 10) c) c') (m + 22 + m' + 1 + 2 * b + 1) := evRead inferInstance h'
instance {S : Finset (Party G)} {r} [h : Ev E v ((S.sort (· ≤ ·)).map fun i => G.point i) r c m] : Ev E v (points S) r c m := h
instance {S name ρ r} [h : Ev E v (if j ∈ S then recsOf s.stored (name, ρ, j) else recsAt s.stored (name, ρ)) r c m] : Ev E v (heldOf s j S name ρ) r c m := h
instance (priority := 430) {x : KeyInfo} [h : Ev E v x record c m] : Ev E v x (sized (2 ^ 16)) c m := h.as fun _ g => g.1
instance (priority := 430) [Fair G] {S : Finset (Party G)} [h : Ev E v S seatSet c m] : Ev E v S (sized (2 ^ 17)) c m :=
  h.as fun _ u => ⟨u.1, Narrow'.out _ _ u⟩
theorem rec_self {x : KeyInfo} (h : record x w) : record x (code x) := h.1.1 ▸ h
theorem batch_size [Fair G] {S : Finset (Party G)} {x : KeyInfo} (e : #S ≤ 128) (h : record x w) (a b c : Fin 256) :
    (code (Task.batch S x ⟨a.val, b.val, c.val⟩ : Task G)).size ≤ β + 2 ^ 17 := by
  have := (rec_self h).1.2; have := set_size S
  have := size_le_of_lt (d := 8) a.isLt; have := size_le_of_lt (d := 8) b.isLt; have := size_le_of_lt (d := 8) c.isLt
  have : (num 1).size = 2 := by decide +kernel
  change (num 1).size + ((code S).size + ((code x).size + ((code a.val).size + ((code b.val).size + (code c.val).size + 1) + 1) + 1) + 1) + 1 ≤ _
  omega
instance (priority := 1100) [Fair G] {S T : Finset (Party G)} [h : Ev E v S seatSet c m] [h' : Ev E v T seatSet c' m'] :
    Ev E v (S = T) (sized 2) (ap .eq c c') (m + m' + 1 + 2 ^ 18 + 1) := h.op .eq h' fun _ _ p q => by
  have := Narrow'.out _ _ p; have := Narrow'.out _ _ q
  refine ⟨⟨?_, by simp only [Op.run]; split_ifs <;> decide⟩, by simp only [Op.run]; omega⟩
  rw [p.1, q.1]; simp only [Op.run, (Inj.out (α := Finset (Party G))).eq_iff]; by_cases e : S = T <;> simp [e, code]
variable (k)
theorem named_does : Does k (2 ^ 17) (fun β => such (Cost.both (held k β) (Cost.both (seat (G := G)) (Cost.both (strings β 8) (Cost.both (sized (α := ℕ) β)
    (seatSet (G := G)))))) fun x => #x.2.2.2.2 ≤ 128) (fun x => named' x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (fun β _ => Cost.both (draft β) (table cnt))
    ⟨17 * 2 ^ 38, 51, 0, 513, 0, 0, 3, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have : (num 1).size = 2 ∧ (num 2).size = 3 := by decide +kernel
    have := L.large.1; have := set_size x.2.2.2.2; have := h.2
    apply wLe
    · beta_reduce; unfold named'; apply wIte Ev.wantCode
      · intro _; apply wNeed Ev.wantCode; intro _
        refine wPure (evBoth (evDraft ((Ev.want (e := x.2.2.2.1) (r := sized β)).tag 0 fun _ g => by rw [g.1]; rfl) ?_ trivial) Ev.want)
        have := h.1.2.2.2.1; change 1 + (code x.2.2.2.1).size + 1 ≤ _; rw [← this.1]; have := this.2; omega
      intro _; apply wIte Ev.wantCode
      · intro _; apply wElim inferInstance
        · exact fun _ => wFail
        intro y _; apply wNext ((keyHash_does k).call (x := y.a.1) Ev.want); intro z
        apply wNeed Ev.wantCode; intro _
        exact wPure (evBoth (evDraft ((Ev.wantCode (e := (x.2.2.2.2, y.a.1, ((x.2.2.1.getD 2 []).getD 0 0).val, 0, 0))).tag 1 fun _ g => by rw [g.1]; rfl)
          (batch_size h.2 y.ok.1 _ 0 0) (rec_self y.ok.1)) Ev.want)
      intro _; apply wIte Ev.wantCode
      · intro _; apply wElim inferInstance
        · exact fun _ => wFail
        intro y _; apply wNext ((keyHash_does k).call (x := y.a.1) Ev.want); intro z
        apply wNeed Ev.wantCode; intro _
        exact wPure (evBoth (evDraft ((Ev.wantCode (e := (x.2.2.2.2, y.a.1, ((x.2.2.1.getD 2 []).getD 0 0).val, ((x.2.2.1.getD 6 []).getD 0 0).val,
          ((x.2.2.1.getD 6 []).getD 1 0).val))).tag 1 fun _ g => by rw [g.1]; rfl) (batch_size h.2 y.ok.1 _ _ _) (rec_self y.ok.1)) Ev.want)
      intro _; apply wIte Ev.wantCode
      · intro _; apply wElim inferInstance
        · exact fun _ => wFail
        intro y _; apply wElim inferInstance
        · exact fun _ => wFail
        intro ρ _; apply wNext ((keyHash_does k).call (x := y.a.1) Ev.want); intro z
        apply wNeed Ev.wantCode; intro _
        refine wPure (evBoth (evDraft ((Ev.wantCode (e := (x.2.2.2.2, y.a.1, ρ.a))).tag 2 fun _ g => by rw [g.1]; rfl) ?_ (rec_self y.ok.1))
          ((Ev.wantCode (e := x.2.1 ∈ x.2.2.2.2)).branch (fun _ => test_zero) (fun g => by rw [if_pos g]; exact Ev.want)
            fun g => by rw [if_neg g]; exact Ev.want))
        have := (rec_self y.ok.1).1.2; have : (code ρ.a).size ≤ β := ρ.ok.1 ▸ ρ.ok.2
        change (num 2).size + ((code x.2.2.2.2).size + ((code y.a.1).size + (code ρ.a).size + 1) + 1) + 1 ≤ _; omega
      · exact fun _ => wFail
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Wire
