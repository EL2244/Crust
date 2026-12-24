import Gyre.Records.Proof.RelabelBase
import Gyre.Records.Proof.FollowAsk
/-! # Which reads of game 3 move to the oracles of the ideal game -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf program slice)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} (g : Whole p π) (keys : ℕ → Party p → Key) (s : Shadow p π)

def keyHalf (sid : Batch p π) (V : Script p π) (i l : Party p) : Option Key := (V.heads i).bind fun h =>
  if i ∈ p.C then ((s.find sid i h.wires).bind (·.keys l)).map fun k => gPub g (.half k sid i l)
  else ((s.dealer sid i).filter fun _ => l ∈ sid.1.com.members).map fun y => gPriv g (.half (y.2.1 l) sid i l)
def Owns (sid : Batch p π) (i : Party p) (w : Wires p π) : Prop := ∃ x ∈ s.dealer sid i, ∃ h ∈ x.2.2, h.wires = w
/-- The read `a` of game 3 is the read `b` of the ideal game. -/
inductive Trans : In p π ⊕ In p π → HashIn p ⊕ Sid p × View p → Prop
  | corrupt {sid i w a e} : trSid s sid = some a → i ∈ p.C → s.find sid i w = some e → Trans (.inl (.deal sid i w)) (.inl (a, .inl (i, some e.points)))
  | honest {sid i w a} : trSid s sid = some a → i ∉ p.C → Owns s sid i w → Trans (.inl (.deal sid i w)) (.inl (a, .inl (i, none)))
  | coin {sid V a W} : trSid s sid = some a → trView s sid V = some W → Trans (.inl (.coin sid V)) (.inl (a, .inr W))
  | mixed {sid V a W G v i l x y} : trSid s sid = some a → trView s sid V = some W → i ≠ l ∧ (i ∈ p.C ∨ l ∈ p.C) →
      keyHalf g s sid V i l = some x → keyHalf g s sid V l i = some y → Trans (.inl (.pad (x + y) sid V G v i l)) (.inr (a, W))
  | pair {sid V a W G v i l x y} : trSid s sid = some a → trView s sid V = some W → drawn keys sid i l = some x → drawn keys sid l i = some y →
      Trans (.inr (.pad (gPriv g (.half x sid i l) + gPriv g (.half y sid l i)) sid V G v i l)) (.inr (a, W))
def MissV (sid : Batch p π) (V : Script p π) : Prop := ∃ i ∉ p.C, ∃ k ∈ V.heads i, ¬ ∃ x ∈ s.dealer sid i, x.2.2 = some k
/-- The name is too long, or one of its transcripts holds a header that an honest dealer did not make. -/
def MissN : Label p π → Prop
  | .born R r M V .. => MissV s (.keygen R r, M) V
  | .moved old R r M V => π.slots ≤ old.depth ∨ MissN old ∨ MissV s (.reshare old R r, M) V
def MissJ (x : Job p π) : Prop := x.name.elim False (MissN s)
/-- The read does not translate, and only a dealing whose hash it names could change that. -/
def Stuck : In p π ⊕ In p π → Prop
  | .inl (.deal sid i w) => MissJ s sid.1 ∨ i ∉ p.C ∧ ¬ Owns s sid i w
  | .inl (.coin sid V) => MissJ s sid.1 ∨ MissV s sid V
  | .inl (.pad k sid V _ _ i l) => (i = l ∨ i ∉ p.C ∧ l ∉ p.C) ∨ MissJ s sid.1 ∨ MissV s sid V ∨
      (trView s sid V).isSome ∧ ∀ x ∈ keyHalf g s sid V i l, ∀ y ∈ keyHalf g s sid V l i, k ≠ x + y
  | .inr (.pad _ sid V ..) => MissJ s sid.1 ∨ MissV s sid V
  | .inr _ => True
  | .inl _ => True
variable {g keys s} {s' : Shadow p π}
theorem MissV.none {sid V} (h : MissV s sid V) : trView s sid V = none := by
  obtain ⟨i, hi, k, hk, h⟩ := h
  unfold trView; rw [if_neg fun a => ?_]
  have := a i k hk
  rw [trHead, if_neg hi, if_neg h] at this; cases this
theorem MissN.none {a} (h : MissN s a) : trName s a = none := by
  induction a with
  | born => simp [trName, MissV.none h]
  | moved old R r M V ih =>
    rcases h with h | h | h
    · rw [trName, if_pos h]
    · simp [trName, ih h]
    · simp [trName, h.none]
theorem MissJ.none {sid : Batch p π} (h : MissJ s sid.1) : trSid s sid = none := by
  obtain ⟨_ | _ | _, M⟩ := sid
  · exact h.elim
  all_goals simp [trSid, trTask, trKind, MissN.none h]
theorem Stuck.not {a b} (h : Stuck g s a) (t : Trans g keys s a b) : False := by
  cases t with
  | corrupt h1 h2 => exact h.elim (fun h => by simp [h.none] at h1) fun h => h.1 h2
  | honest h1 _ h3 => exact h.elim (fun h => by simp [h.none] at h1) fun h => h.2 h3
  | coin h1 h2 => exact h.elim (fun h => by simp [h.none] at h1) fun h => by simp [h.none] at h2
  | mixed h1 h2 h3 h4 h5 =>
    rcases h with h | h | h | h
    · exact h.elim h3.1 fun h => h3.2.elim h.1 h.2
    · simp [h.none] at h1
    · simp [h.none] at h2
    · exact h.2 _ h4 _ h5 rfl
  | pair h1 h2 => exact h.elim (fun h => by simp [h.none] at h1) fun h => by simp [h.none] at h2
theorem keyHalf_wider (w : Wider s s') {sid V} (h : (trView s sid V).isSome) (i l) : keyHalf g s' sid V i l = keyHalf g s sid V i l := by
  unfold keyHalf
  cases e : V.heads i with
  | none => rfl
  | some k =>
    have t : (trHead s sid i k).isSome := by
      unfold trView at h; split at h
      · next a => exact a i k e
      · cases h
    unfold trHead at t
    simp only [Option.bind_some]; split
    · next c =>
      obtain ⟨y, hy⟩ : ∃ y, s.find sid i k.wires = some y := by simpa [c, Option.isSome_iff_exists] using t
      rw [hy, w.find hy]
    · next c =>
      rw [if_neg c] at t; split at t
      · next a => obtain ⟨y, hy, -⟩ := a; rw [hy, w.2 _ _ y hy]
      · cases t
theorem Trans.wider (w : Wider s s') {a b} (t : Trans g keys s a b) : Trans g keys s' a b := by
  cases t with
  | corrupt h1 h2 h3 => exact .corrupt (w.sid h1) h2 (w.find h3)
  | honest h1 h2 h3 => obtain ⟨x, hx, h⟩ := h3; exact .honest (w.sid h1) h2 ⟨x, w.2 _ _ x hx, h⟩
  | coin h1 h2 => exact .coin (w.sid h1) (w.view h2)
  | mixed h1 h2 h3 h4 h5 =>
    exact .mixed (w.sid h1) (w.view h2) h3 (by rwa [keyHalf_wider w (by simp [h2])]) (by rwa [keyHalf_wider w (by simp [h2])])
  | pair h1 h2 h3 h4 => exact .pair (w.sid h1) (w.view h2) h3 h4
theorem Trans.one {a b b'} (t : Trans g keys s a b) (t' : Trans g keys s a b') : b = b' := by
  generalize e : a = a' at t'
  cases t <;> cases t' <;> simp_all
/-- The places of the ideal tables that a read uses. -/
def Cell (wd : Batch p π → Script p π → ℕ) : In p π ⊕ In p π → HashIn p ⊕ Sid p × View p → Ask p → Prop
  | _, .inl b, c => c = .inl b
  | a, .inr b, c => ∃ k sid V G v i l, a.elim id id = .pad k sid V G v i l ∧ ∃ n, c = .inr (b.1, b.2, G, n, i, l) ∧
      start (wd sid V) #V.D v ≤ n ∧ n < start (wd sid V) #V.D (v + 1)
theorem start_one {n m v v' x : ℕ} (a : start n m v ≤ x) (b : x < start n m (v + 1)) (a' : start n m v' ≤ x) (b' : x < start n m (v' + 1)) : v = v' := by
  have mono {u u' : ℕ} (h : u ≤ u') : start n m u ≤ start n m u' := Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  rcases lt_trichotomy v v' with h | h | h
  · exact absurd ((mono h).trans a') (not_le.2 b)
  · exact h
  · exact absurd ((mono h).trans a) (not_le.2 b')
theorem Trans.inj [Countable π.kem.EK] (L : Listed g s) (short : s.entries.length < q ^ 16) {wd a a' b b' c} (t : Trans g keys s a b) (t' : Trans g keys s a' b')
    (hc : Cell wd a b c) (hc' : Cell wd a' b' c) : a = a' := by
  have pads {k sid V G v i l k' sid' V' G' v' i' l' x W x' W'} {a a' : In p π ⊕ In p π} (e : a.elim id id = .pad k sid V G v i l)
      (e' : a'.elim id id = .pad k' sid' V' G' v' i' l') (hc : Cell wd a (.inr (x, W)) c) (hc' : Cell wd a' (.inr (x', W')) c)
      (h1 : trSid s sid = some x) (h2 : trView s sid V = some W) (k1 : trSid s sid' = some x') (k2 : trView s sid' V' = some W') :
      sid = sid' ∧ V = V' ∧ G = G' ∧ v = v' ∧ i = i' ∧ l = l' := by
    obtain ⟨_, _, _, _, _, _, _, d, n, rfl, n1, n2⟩ := hc
    obtain ⟨_, _, _, _, _, _, _, d', n', f, n1', n2'⟩ := hc'
    cases e.symm.trans d; cases e'.symm.trans d'; cases f
    obtain rfl := sid_inj L short h1 k1; obtain rfl := view_inj L short h2 k2
    exact ⟨rfl, rfl, rfl, start_one n1 n2 n1' n2', rfl, rfl⟩
  have no {b x} {a : In p π ⊕ In p π} (h : Cell wd a (.inr x) (.inl b)) : False := by obtain ⟨_, _, _, _, _, _, _, -, _, e, -⟩ := h; cases e
  cases t with
  | corrupt h1 h2 h3 =>
    cases hc
    cases t' <;> first | exact (no hc').elim | simp only [Cell, Sum.inl.injEq, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, and_false] at hc'
    obtain ⟨-, rfl, e⟩ := hc'
    obtain ⟨rfl, rfl⟩ := find_inj L short h3 ‹_› e; rfl
  | honest h1 h2 h3 =>
    cases hc
    cases t' <;> first | exact (no hc').elim | simp only [Cell, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, and_false, and_true] at hc'
    obtain ⟨rfl, rfl⟩ := hc'
    rename_i k1 _ k3
    obtain rfl := sid_inj L short h1 k1
    obtain ⟨x, hx, h, hh, rfl⟩ := h3; obtain ⟨x', hx', h', hh', rfl⟩ := k3
    cases hx.symm.trans hx'; cases hh.symm.trans hh'; rfl
  | coin h1 h2 =>
    cases hc
    cases t' <;> first | exact (no hc').elim | simp only [Cell, Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq, reduceCtorEq, and_false] at hc'
    obtain ⟨rfl, rfl⟩ := hc'
    rename_i k1 k2
    obtain rfl := sid_inj L short h1 k1; obtain rfl := view_inj L short h2 k2; rfl
  | mixed h1 h2 h3 h4 h5 =>
    cases t' with
    | mixed k1 k2 _ k4 k5 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := pads rfl rfl hc hc' h1 h2 k1 k2
      cases h4.symm.trans k4; cases h5.symm.trans k5; rfl
    | pair k1 k2 k3 k4 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := pads rfl rfl hc hc' h1 h2 k1 k2
      exact h3.2.elim (fun c => by simp [drawn, c] at k3) fun c => by simp [drawn, c] at k4
    | _ => cases hc'; exact (no hc).elim
  | pair h1 h2 h3 h4 =>
    cases t' with
    | mixed k1 k2 k3 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := pads rfl rfl hc hc' h1 h2 k1 k2
      exact k3.2.elim (fun c => by simp [drawn, c] at h3) fun c => by simp [drawn, c] at h4
    | pair k1 k2 k3 k4 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := pads rfl rfl hc hc' h1 h2 k1 k2
      cases h3.symm.trans k3; cases h4.symm.trans k4; rfl
    | _ => cases hc'; exact (no hc).elim
/-- A new dealer appears only with a header whose wire to the next member has the hash `κ`. -/
def Adds (s s' : Shadow p π) (κ : Set Digest) : Prop := Wider s s' ∧ ∀ sid i, ∀ x ∈ s'.dealer sid i,
  s.dealer sid i = some x ∨ ∀ h ∈ x.2.2, ∃ a ∈ h.wires (anchor sid.1.com sid.2 i), a.kappa ∈ κ
theorem MissV.adds {κ sid V} (w : Adds s s' κ) (h : MissV s sid V) : MissV s' sid V ∨ ∃ c ∈ κ, c ∈ V.names sid := by
  obtain ⟨i, hi, k, hk, h⟩ := h
  by_cases e : ∃ x ∈ s'.dealer sid i, x.2.2 = some k
  · obtain ⟨x, hx, e⟩ := e
    rcases w.2 _ _ x hx with o | o
    · exact (h ⟨x, o, e⟩).elim
    · obtain ⟨a, ha, c⟩ := o k e; exact .inr ⟨_, c, i, k, hk, a, ha, rfl⟩
  · exact .inl ⟨i, hi, k, hk, e⟩
theorem MissN.adds {κ a} (w : Adds s s' κ) (h : MissN s a) : MissN s' a ∨ ∃ c ∈ κ, c ∈ a.names := by
  induction a with
  | born => exact MissV.adds w h
  | moved old R r M V ih =>
    by_cases d : π.slots ≤ old.depth
    · exact .inl (.inl d)
    rw [Label.names, if_neg d]
    rcases h with h | h | h
    · exact (d h).elim
    · exact (ih h).imp (fun h => .inr (.inl h)) fun ⟨c, a, b⟩ => ⟨c, a, .inl b⟩
    · exact (h.adds w).imp (fun h => .inr (.inr h)) fun ⟨c, a, b⟩ => ⟨c, a, .inr b⟩
theorem MissJ.adds {κ} {j : Job p π} (w : Adds s s' κ) (h : MissJ s j) : MissJ s' j ∨ ∃ c ∈ κ, c ∈ j.names := by
  cases j with
  | keygen => exact h.elim
  | sign => exact MissN.adds w h
  | reshare => exact MissN.adds w h
theorem Stuck.adds {κ a} (w : Adds s s' κ) (h : Stuck g s a) : Stuck g s' a ∨ ∃ c ∈ κ, c ∈ (a.elim id id).names := by
  have J {j : Job p π} {A} (h : MissJ s j) : MissJ s' j ∨ ∃ c ∈ κ, c ∈ j.names ∪ A := (h.adds w).imp id fun ⟨c, a, b⟩ => ⟨c, a, .inl b⟩
  have W {sid V A} (h : MissV s sid V) : MissV s' sid V ∨ ∃ c ∈ κ, c ∈ A ∪ V.names sid := (h.adds w).imp id fun ⟨c, a, b⟩ => ⟨c, a, .inr b⟩
  rcases a with x | x <;> cases x <;> try exact .inl trivial
  · rcases h with h | h | h | h
    · exact .inl (.inl h)
    · exact (J h).imp (fun h => .inr (.inl h)) id
    · exact (W h).imp (fun h => .inr (.inr (.inl h))) id
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h.1
      exact .inl (.inr (.inr (.inr ⟨by simp [w.1.view hb], by rw [keyHalf_wider w.1 h.1, keyHalf_wider w.1 h.1]; exact h.2⟩)))
  · rcases h with h | ⟨hi, h⟩
    · exact (J h).imp .inl id
    · rename_i sid i v
      by_cases e : Owns s' sid i v
      · obtain ⟨x, hx, k, hk, rfl⟩ := e
        rcases w.2 _ _ x hx with o | o
        · exact (h ⟨x, o, k, hk, rfl⟩).elim
        · obtain ⟨a, ha, c⟩ := o k hk; exact .inr ⟨_, c, .inr ⟨a, ha, rfl⟩⟩
      · exact .inl (.inr ⟨hi, e⟩)
  · exact h.elim (fun h => (J h).imp .inl id) fun h => (W h).imp .inr id
  · exact h.elim (fun h => (J h).imp .inl id) fun h => (W h).imp .inr id
theorem Stuck.same {a} (w : Wider s s') (e : s'.dealer = s.dealer) (h : Stuck g s a) : Stuck g s' a :=
  (h.adds (κ := ∅) ⟨w, fun _ _ _ hx => .inl (e ▸ hx)⟩).resolve_right fun ⟨_, c, _⟩ => c
end Gyre.Records.Shape
