import Rime.Mldsa87.Proof.HashBytes.OrderSize
import Shared.Games.Base.MeanRime
noncomputable section
namespace Rime.Mldsa87.Whole
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Encoding
variable {G : Setting} {T : Signer G} (C : Coding T) {α β ι : Type}
def Tidy (p : Y T α) (P : α → Prop) : Prop := Proper (Good C) Rare p.run fun o => ∀ a ∈ o, P a
variable {C}
theorem tidy_mono {p : Y T α} {P P' : α → Prop} (h : Tidy C p P) (e : ∀ a, P a → P' a) : Tidy C p P' :=
  proper_mono h fun _ k a m => e a (k a m)
theorem tidy_pure {a : α} {P : α → Prop} (h : P a) : Tidy C (pure a) P := fun _ e => Option.some.inj e ▸ h
theorem tidy_fail {P : α → Prop} : Tidy C failure P := fun _ e => nomatch e
theorem tidy_bind {p : Y T α} {f : α → Y T β} {P : α → Prop} {P' : β → Prop} (h : Tidy C p P) (h' : ∀ a, P a → Tidy C (f a) P') :
    Tidy C (p >>= f) P' := proper_bind (p := p.run) h fun | some a, k => h' a (k a rfl) | none, _ => fun _ e => nomatch e
theorem tidy_then {p : Y T α} {f : α → Y T β} {P' : β → Prop} (h : Tidy C p fun _ => True) (h' : ∀ a, Tidy C (f a) P') :
    Tidy C (p >>= f) P' := tidy_bind h fun a _ => h' a
theorem tidy_map {p : Y T α} (f : α → β) (h : Tidy C p fun _ => True) : Tidy C (f <$> p) fun _ => True :=
  proper_bind (p := p.run) h fun | some _, _ => fun _ _ => trivial | none, _ => fun _ _ => trivial
theorem tidy_discard {p : Y T α} (h : Tidy C p fun _ => True) : Tidy C (discard p) fun _ => True := tidy_map _ h
theorem tidy_test (b : Prop) : Tidy C (test b) fun _ => b := by
  unfold test; split_ifs with e
  · exact tidy_pure e
  · exact tidy_fail
theorem tidy_tested {b : Prop} {f : Unit → Y T β} {P : β → Prop} (h : b → Tidy C (f ()) P) : Tidy C (test b >>= f) P :=
  tidy_bind (tidy_test b) fun _ => h
theorem tidy_any (b : Prop) : Tidy C (test b) fun _ => True := tidy_mono (tidy_test b) fun _ _ => trivial
theorem tidy_need (o : Option α) : Tidy C (need o) fun _ => True := fun _ _ => trivial
theorem tidy_call {x : Point G} (h : Good C (.h x)) : Tidy C (H x) fun _ => True := ⟨h, fun _ => .inr fun _ _ => trivial⟩
theorem tidy_expand (x : Key) : Tidy C (expandA x) fun _ => True := ⟨.inl ⟨x, rfl⟩, fun _ => .inr fun _ _ => trivial⟩
theorem tidy_sample (p : PMF α) : Tidy C (OptionT.lift (sample p)) fun _ => True := fun _ _ _ _ => trivial
theorem tidy_ite {p p' : Y T α} {b : Prop} {d : Decidable b} {P : α → Prop} (h : Tidy C p P) (h' : Tidy C p' P) :
    Tidy C (@ite _ b d p p') P := by split_ifs <;> assumption
theorem tidy_elim {o : Option β} {p : Y T α} {f : β → Y T α} {P : α → Prop} (h : Tidy C p P) (h' : ∀ b, Tidy C (f b) P) :
    Tidy C (o.elim p f) P := by cases o; exacts [h, h' _]
theorem tidy_length {l : List ι} {f : ι → Y T α} (h : ∀ i ∈ l, Tidy C (f i) fun _ => True) :
    Tidy C (l.mapM f) fun r => r.length = l.length := by
  induction l with
  | nil => exact tidy_pure rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    exact tidy_then (h a (by simp)) fun _ => tidy_bind (ih fun i m => h i (by simp [m])) fun _ e => tidy_pure (by simp [e])
theorem tidy_each {l : List ι} {f : ι → Y T α} {P : α → Prop} (h : ∀ i ∈ l, Tidy C (f i) P) :
    Tidy C (l.mapM f) fun r => ∀ a ∈ r, P a := by
  induction l with
  | nil => exact tidy_pure (by simp)
  | cons a l ih =>
    rw [List.mapM_cons]
    exact tidy_bind (h a (by simp)) fun _ x => tidy_bind (ih fun i m => h i (by simp [m])) fun _ e =>
      tidy_pure (List.forall_mem_cons.2 ⟨x, e⟩)
theorem tidy_mapM {l : List ι} {f : ι → Y T α} (h : ∀ i ∈ l, Tidy C (f i) fun _ => True) : Tidy C (l.mapM f) fun _ => True :=
  tidy_mono (tidy_length h) fun _ _ => trivial
theorem tidy_all {l : List ι} {f : ι → Y T Unit} (h : ∀ i ∈ l, Tidy C (f i) fun _ => True) : Tidy C (all l f) fun _ => True := by
  induction l with
  | nil => exact tidy_pure trivial
  | cons a l ih => exact tidy_then (h a (by simp)) fun _ => ih fun i m => h i (by simp [m])
theorem num_lt (h : G.n ≤ 8) (i : Party G) : number i < 2 ^ 16 := by have := i.2; unfold number; omega
theorem width_lt (h : G.n ≤ 8) : G.width ≤ 264 := by have := parts_len h; unfold Setting.width; omega
theorem hide_lt (h : G.n ≤ 8) (x : List Key) (pad : Fin G.width → Key) : (hide x pad).length < 2 ^ 40 := by
  have := width_lt h; simp only [hide, List.length_zipWith, List.length_ofFn]; omega
theorem xor_lt (h : G.n ≤ 8) (x : Bytes) (pad : B (32 * G.width)) : (xorBytes x pad.bytes).length < 2 ^ 20 := by
  have := width_lt h; simp only [xorBytes, List.length_zipWith, bytes_length]; omega
theorem led_lt (h : G.n ≤ 8) (i : Party G) : (dealtBy i).length ≤ 256 := (List.length_filter_le ..).trans (parts_len h)
theorem sent_lt (h : G.n ≤ 8) (i j : Party G) : (sent i j).length ≤ 256 := (List.length_filter_le ..).trans (led_lt h i)

variable (S : C.Sound) (z : Sizes C.w)
include S z
theorem tidy_H {x : Point G} (h : Small x) : Tidy C (H x) fun _ => True := tidy_call (good_small S z h)
theorem tidy_tries (key : Key) (sid : Dig) (c : PieceSet G) (l : List (Fin 64)) : Tidy C (pieceTries key sid c l) fun _ => True := by
  induction l with
  | nil => exact tidy_fail
  | cons r l ih =>
    simp only [pieceTries]
    refine tidy_then (tidy_H S z (x := .piece ..) trivial) fun _ => ?_
    with_reducible exact tidy_then (tidy_need _) fun _ => tidy_ite (tidy_pure trivial) ih
theorem tidy_piece (x : Key) (sid : Dig) (c : PieceSet G) : Tidy C (piece x sid c) fun _ => True :=
  tidy_then (tidy_H S z (x := .pieceKey ..) trivial) fun _ => tidy_tries S z ..
theorem tidy_keyId (K : Key) (sid : Dig) (i j : Party G) : Tidy C (keyId K sid i j) fun _ => True :=
  tidy_then (tidy_H S z (x := .id _) trivial) fun _ => tidy_pure trivial
theorem tidy_hostSign (x c m r) : Tidy C (identitySign x c m r) fun _ => True :=
  tidy_then (tidy_H S z (x := .identity _) trivial) fun _ => tidy_then (tidy_need _) fun _ => tidy_then (tidy_any _) fun _ => tidy_pure trivial
theorem tidy_payload (rs) (i j : Party G) : Tidy C (dealSeeds rs i j) fun r => r.length < 2 ^ 40 :=
  tidy_mono (tidy_length fun _ _ => tidy_H S z (x := .dealDraw ..) trivial) fun _ e => by have := sent_lt z.few i j; omega
theorem tidy_view (V) {k : ℕ} (hk : k < 2 ^ 16) {es : Party G → Entry G} (h : ∀ j, Small (.entry (es j))) :
    Tidy C (view V k es) fun _ => True :=
  tidy_bind (tidy_length fun j _ => tidy_H S z (x := .entry _) (h j)) fun _ e =>
    tidy_H S z (x := .view ..) ⟨hk, by have := z.few; rw [e, parties_len]; omega, by simp⟩
theorem tidy_unbox (x gid) {j : ℕ} (h : j < 2 ^ 16) (b) : Tidy C (unbox x gid j b) fun _ => True :=
  tidy_then (tidy_H S z (x := .box ..) trivial) fun p => tidy_then
    (tidy_H S z (x := .mac ..) ⟨h, (xor_lt z.few _ p).trans (by norm_num)⟩) fun _ => tidy_then (tidy_any _) fun _ => tidy_pure trivial
theorem tidy_load (P i x) : Tidy C (load P i x) fun _ => True := by
  simp only [load]
  repeat' first
    | with_reducible first
      | exact tidy_pure trivial | exact tidy_any _ | exact tidy_expand _ | exact tidy_piece S z .. | exact tidy_keyId S z ..
      | apply tidy_then | apply tidy_ite | apply tidy_mapM | apply tidy_all | intro _
    | exact tidy_H S z (x := .rootKey _) trivial
theorem tidy_check {p : Description G} (h : p.name.length < 256) (r) : Tidy C (check p r) fun g => g.rho = r.publicValues.rho := by
  refine tidy_tested fun t => tidy_then (tidy_H S z (x := .description _) h) fun _ => tidy_then (tidy_H S z (x := .publicValues _) fun j => (t j).1) fun _ =>
    tidy_then (tidy_H S z (x := .group ..) trivial) fun _ => tidy_then (tidy_all fun j _ => tidy_then (tidy_H S z (x := .certify ..)
      ⟨num_lt z.few j, ?_⟩) fun _ => tidy_any _) fun _ => tidy_then (tidy_expand _) fun _ => tidy_pure rfl
  have : (held j).length ≤ 256 := (List.length_filter_le ..).trans (parts_len z.few)
  have := z.few
  rw [(t j).2, secretLength]; split_ifs <;> omega
theorem tidy_recover {p : Description G} (h : p.name.length < 256) (x i r) : Tidy C (recover p x i r) fun _ => True :=
  tidy_bind (tidy_check S z h r) fun _ _ => tidy_then (tidy_unbox S z _ _ (num_lt z.few i) _) fun _ =>
    tidy_then (tidy_load S z ..) fun _ => tidy_pure trivial
theorem tidy_root {r : Root G} (h : C.FairRoot r) : Tidy C r.value fun _ => True := by
  cases r
  · exact tidy_H S z (x := .description _) h
  · exact tidy_call (good_root h)
theorem tidy_away (x : Key) {a : Away G} (h : C.FairAway a) : Tidy C (a.answer x) fun _ => True := by
  cases a with
  | run r _ => exact tidy_then (tidy_root S z h) fun _ => tidy_H S z (x := .run ..) trivial
  | round V k j _ _ =>
    refine tidy_then ?_ fun _ => tidy_then (tidy_H S z (x := .round ..) ⟨h.1, h.2.1⟩) fun _ => tidy_hostSign S z ..
    cases V with
    | root r => exact tidy_root S z h.2.2
    | near r s => exact tidy_then (tidy_root S z h.2.2.1) fun _ => tidy_H S z (x := .view ..) h.2.2.2
    | far V s s' => exact tidy_then (tidy_H S z (x := .view ..) h.2.2.1) fun _ => tidy_H S z (x := .view ..) h.2.2.2
  | certify r V pub j secret tail _ =>
    obtain ⟨a, b, c, d⟩ := h
    refine tidy_then (tidy_root S z a) fun _ => tidy_then (tidy_H S z (x := .group ..) trivial) fun _ =>
      tidy_then (tidy_H S z (x := .mac ..) ⟨b, by omega⟩) fun _ => tidy_then (tidy_H S z (x := .box ..) trivial) fun p =>
      tidy_then (tidy_H S z (x := .certify ..) ⟨b, ?_⟩) fun _ => tidy_then (tidy_hostSign S z ..) fun _ => tidy_pure trivial
    have := xor_lt z.few secret p
    simp only [List.length_append]; omega
  | reopen r V pub j b _ =>
    obtain ⟨a, c, d⟩ := h
    exact tidy_then (tidy_root S z a) fun _ => tidy_then (tidy_H S z (x := .group ..) trivial) fun _ =>
      tidy_then (tidy_H S z (x := .identity _) trivial) fun _ => tidy_then (tidy_H S z (x := .certify ..) ⟨c, by omega⟩) fun _ =>
      tidy_then (tidy_any _) fun _ => tidy_H S z (x := .box ..) trivial
  | ack => exact tidy_hostSign S z ..
end Rime.Mldsa87.Whole
