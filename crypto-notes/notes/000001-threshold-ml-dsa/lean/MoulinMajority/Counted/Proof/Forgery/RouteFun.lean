import Moulin.Counted.BoxAnnex
import MoulinMajority.Counted.Proof.Forgery.PackStub
import MoulinMajority.Counted.Proof.Forgery.Plan
import MoulinMajority.Counted.Proof.Programs.LawCodeFun
open Cost MoulinMajority.Counted.Programs.Code
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 600
namespace MoulinMajority.Counted.Forgery.Route
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common Cost.Val MoulinMajority.Counted.Programs
open MoulinMajority.Counted.Programs.Code (stem picked routed g_stem prf_stem place_stem pub_size code_bytes)
open Cost.Data (code)
variable {Z : Type} {V : Z → Type} {E : Library} {m s π g : ℕ}

theorem tolls_le {a b : ℕ} (h : g * b ≤ π) (e : a ≤ b := by first | decide +kernel | omega) : g * a ≤ π := (Nat.mul_le_mul_left g e).trans h
def streamToll (g : ℕ) : ℕ := g * 246785
theorem whole_near : streamToll g ≤ near g := Nat.mul_le_mul_left g (by decide +kernel)
theorem whole_far (β : ℕ) : streamToll g ≤ far β g := Nat.mul_le_mul_left g (by unfold big; omega)

abbrev askCode (m : ℕ) : Code := .comp (.keep 1) (.pair .id (.num m))
abbrev topCode (m : ℕ) : Code := .comp (ap .add .id (ap .shl (.num 1) (.num m))) (askCode m)
section
variable [F : Flips E] [T : Tolls E g] {e : Z → ℕ × Val} {d : (z : Z) → Val → V z} {z : Z} {key : Val} (he : e z = (1, pair key (num m)))
  (hs : key.size ≤ s) (hm : m.size ≤ 28) (ht : g * ((s + 30) / 1088 + m / 1088 + 1) ≤ π)
include he hs hm ht
omit F in
theorem toll_le : E.toll (.inr (e z)) ≤ π :=
  he ▸ (T.bits _).trans (tolls_le ht (show (key.size + (m.size + 1) + 1) / 1088 + m / 1088 + 1 ≤ _ by omega))
theorem ask_ex : Cost.Ex E 0 (ownPort E e d) key (call z) (fun a w => ∃ x, x.size ≤ m ∧ w = num x ∧ a = d z (num x)) (askCode m)
    (2 * s + π + m + 100) := by
  refine ⟨.ask (u := .inr (1, pair key (num m))) (congrArg Sum.inr he.symm) fun a u ⟨ha, hu⟩ => ?_⟩
  rw [he, (F.bits _).1] at hu
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  have := toll_le (E := E) he hs hm ht
  refine .ret ⟨⟨x, Nat.size_le.2 x.isLt, rfl, ha⟩, ?_⟩
  simp only [ownPort, Val.snd, Val.nat, Val.size, (F.bits _).2]; omega
theorem top_ex {r : Cost.Rep (V z)} (hr : ∀ x < 2 ^ m, r (d z (num x)) (num (x + 1 * 2 ^ m))) :
    Cost.Ex E 0 (ownPort E e d) key (call z) r (topCode m) (2 * s + π + 4 * m + 200) := by
  refine ((ask_ex he hs hm ht).recode (n' := 3 * m + 80) fun ⟨a, w, x, h, e₁, e₂⟩ => ?_).mono (fun _ _ => id) (by omega)
  subst e₁ e₂
  have X : Ev E (num x) x (sized (m + 1)) .id 1 := ⟨_, 1, rfl, sized_num.2 ⟨rfl, by omega⟩, le_rfl⟩
  have Y := (ev_num (E := E) (v := num x) 1 2).shl (ev_num m 29 (by omega)) le_rfl
  exact ((inferInstance : Ev E (num x) (x + 1 * 2 ^ m) _ _ _).as fun _ p => p.1 ▸ hr x (Nat.size_le.1 h)).le (by omega)
end

abbrev wholeCode : Code := .comp (.comp (.comp joinCode (.pair (.comp .snd .fst) .snd)) (.pair .id (.comp (askCode (2 ^ 28 - 10240)) .fst)))
  (.pair .id (askCode 10240))
abbrev headCode : Code := .comp (.comp (spreadCode 2 512) .snd) (.pair .id (askCode 10240))
section
variable [Flips E] [Tolls E g] {e : Z × Part → ℕ × Val} {z : Z} {tag : ℕ} {a w y : Val} (he : ∀ p, e (z, p) = spot tag a w y p.bits)
  (hs : (stem tag a w y).size ≤ s)
include he hs
theorem whole_ex (ht : g * (2 * ((s + 30) / 1088) + 246725) ≤ π) : Cost.Ex E 0 (ownPort (V := Parts Z) E e fun z => partOf z.2) (stem tag a w y) (full z) stream wholeCode
    (4 * s + π + (101 * 2 ^ 28 + 300)) := by
  obtain ⟨t₁, t₂, h₁, h₂, t⟩ : ∃ t₁ t₂, g * ((s + 30) / 1088 + 10240 / 1088 + 1) ≤ t₁ ∧
      g * ((s + 30) / 1088 + (2 ^ 28 - 10240) / 1088 + 1) ≤ t₂ ∧ t₁ + t₂ ≤ π := ⟨_, _, le_rfl, le_rfl, (mul_add ..).ge.trans (tolls_le ht)⟩
  have A := ask_ex (E := E) (V := Parts Z) (d := fun z => partOf z.2) (m := 10240) (he .low) hs (by decide) h₁
  have B := ask_ex (E := E) (V := Parts Z) (d := fun z => partOf z.2) (m := 2 ^ 28 - 10240) (he .high) hs (by decide +kernel) h₂
  clear h₁ h₂ ht
  refine (Ex.bind (k := fun u => cat u <$> call (R := Parts Z) (z, .high)) (f := fun _ => stream) (h := A)
    (h' := fun ⟨u, _, x, h, e₁, e₂⟩ => (B.after (c' := .fst) (k := 1) rfl).mapThrough' (n' := 100 * 2 ^ 28 + 5 + 1)
      fun ⟨v, _, x', h', e₃, e₄⟩ => ?_)).mono (fun _ _ => id) (by omega)
  subst e₁ e₂ e₃ e₄; exact evAfter (k := 5) (spread_two h h') rfl
theorem head_ex (ht : g * ((s + 30) / 1088 + 10) ≤ π) :
    Cost.Ex E 0 (ownPort (V := Parts Z) E e fun z => partOf z.2) (stem tag a w y) (short z) heads headCode (2 * s + π + 2 ^ 17) := by
  have A := ask_ex (E := E) (V := Parts Z) (d := fun z => partOf z.2) (m := 10240) (he .low) hs (by decide) (tolls_le ht)
  refine (A.mapThrough' (n' := 2 ^ 16 + 1 + 1) fun ⟨u, _, x, h, e₁, e₂⟩ => ?_).mono (fun _ _ => id) (by omega)
  subst e₁ e₂; exact evAfter (k := 1) (spread_head h) rfl
end

abbrev funCode (c : Code) : Code := Cost.pick .fst [.comp (topCode 512) (.pair (.num 3) (.pair (.num 0) (.pair (.num 0) .snd))),
  .comp c (.pair (.num 4) (.pair (.num 0) .snd)), .comp c (.pair (.num 5) .snd)] 0
abbrev evenCode (c : Code) : Code := Cost.pick .fst [.comp (funCode c) .snd,
  .comp c (.pair (ap .add (.num 6) (.comp .fst .snd)) (.comp .snd .snd))] 0
abbrev cutCode (f : Code → Code) : Code := Cost.pick .fst [.comp (f headCode) .snd, .comp (f wholeCode) .snd] 0
section
variable {Q α : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {r : Cost.Rep α} {c : Code} {n : ℕ} {key w y : Bytes}
theorem hash_ex [Flips E] [Tolls E g] {e : Z × Part → ℕ × Val} {z : Z} (ht : g * ((s + 38) / 1088 + 1) ≤ π) (he : e (z, .hash) = funSpot (.hash y, .hash))
    (hs : (code (Fun.hash y)).size ≤ s) : Cost.Ex E 0 (ownPort (V := Parts Z) E e fun z => partOf z.2) (code (Fun.hash y))
      (call (R := Parts Z) (z, .hash)) (sized (α := Dig) 520) (funCode c) (2 * s + π + 2 ^ 12) := by
  have h := top_ex (E := E) (V := Parts Z) (d := fun z => partOf z.2) (r := sized (α := Dig) 520) (m := 512) (s := s + 8) he (by
    change _ + (code y).size + _ ≤ _ at hs; simp only [Val.size, Nat.size_zero, show Nat.size 3 = 2 from rfl]; omega) (by decide) (tolls_le ht)
    fun x hx => And.intro (code_bytes (k := 64) hx).symm (code_bytes (k := 64) hx ▸ (Small.out (α := Fin 64 → Fin 256) _).trans (by decide))
  exact (Code.picked 0 rfl rfl (h.after (k := 9) rfl)).mono (fun _ _ => id) (by omega)
theorem g_ex (h : Cost.Ex E 0 J (stem 4 (num 0) (code w) (code y)) p r c n) : Cost.Ex E 0 J (code (Fun.g w y)) p r (funCode c) (n + 80) :=
  (Code.picked 1 rfl rfl (h.after (k := 8) rfl)).mono (fun _ _ => id) (by omega)
theorem prf_ex (h : Cost.Ex E 0 J (stem 5 (code key) (code w) (code y)) p r c n) : Cost.Ex E 0 J (code (Fun.prf key w y)) p r (funCode c) (n + 80) :=
  (Code.picked 2 rfl rfl (h.after (k := 6) rfl)).mono (fun _ _ => id) (by omega)
theorem pub_ex {f : Fun} (h : Cost.Ex E 0 J (code f) p r (funCode c) n) : Cost.Ex E 0 J (code (Sum.inl f : Fun ⊕ Place)) p r (evenCode c) (n + 66) :=
  Code.picked 0 rfl rfl (h.after (k := 1) rfl)
theorem place_ex {t : Fin 3} {i : ℕ} (h : Cost.Ex E 0 J (stem (6 + t) (num i) (code w) (code y)) p r c n) :
    Cost.Ex E 0 J (code (Sum.inr (t, i, w, y) : Fun ⊕ Place)) p r (evenCode c) (n + 100) := by
  have : t.val.size ≤ 2 := Nat.size_le.2 (by omega)
  have : Nat.size 6 = 3 := rfl
  exact (Code.picked 1 rfl rfl (h.after (k := Nat.size 6 + 1 + (1 + 1 + 1) + 1 + (Nat.size 6 + t.val.size + 1) + 1 + (1 + 1 + 1) + 1) rfl)).mono
    (fun _ _ => id) (by omega)
variable {A : Type} [Data A] {x : A} {f : Code → Code}
theorem cut_head (h : Cost.Ex E 0 J (code x) p r (f headCode) n) : Cost.Ex E 0 J (code (false, x)) p r (cutCode f) (n + 66) :=
  Code.picked 0 rfl rfl (h.after (k := 1) rfl)
theorem cut_whole (h : Cost.Ex E 0 J (code x) p r (f wholeCode) n) : Cost.Ex E 0 J (code (true, x)) p r (cutCode f) (n + 66) :=
  Code.picked 1 rfl rfl (h.after (k := 1) rfl)
end
variable [Flips E] [Tolls E g] {β t t' f f' : ℕ} (ht : streamToll g ≤ t) (hf : 101 * 2 ^ 28 + 2 ^ 18 + t ≤ f)
include ht hf
theorem fun_routes (ht' : g * (big β / 1088 + 300) ≤ t') (hf' : 2 ^ 29 + 2 ^ 18 + 16 * β + t' ≤ f') :
    Routes (V' := Parts Fun) E (funPort β f f') funWay funSpot (fun z => partOf z.2) (cutCode funCode) := by
  intro z v ⟨e, hs⟩
  cases e
  have b : 2 * (big β + 2 ^ 13 + 8) + t' + 2 ^ 17 + 300 ≤ f' := by unfold big; linarith only [hf']
  rcases z with ⟨_ | _, y | ⟨w, y⟩ | ⟨key, w, y⟩⟩
  · exact routed (f := f') (cut_head (hash_ex (e := funSpot) (s := big β + 2 ^ 13) (tolls_le ht') rfl hs)) (by linarith only [b, hf])
  · exact routed (f := f') (cut_head (g_ex (head_ex (e := funSpot) (fun _ => rfl) (g_stem (s := big β + 2 ^ 13) hs) (tolls_le ht')))) (by linarith only [b, hf])
  · exact routed (f := f') (cut_head (prf_ex (head_ex (e := funSpot) (fun _ => rfl) (prf_stem (s := big β + 2 ^ 13) hs) (tolls_le ht')))) (by linarith only [b, hf])
  · exact routed (f := f) (cut_whole (hash_ex (e := funSpot) (s := 2 ^ 15) (tolls_le ht) rfl hs)) (by linarith only [b, hf])
  · exact routed (f := f) (cut_whole (g_ex (whole_ex (e := funSpot) (fun _ => rfl) (g_stem (s := 2 ^ 15) hs) (tolls_le ht)))) (by linarith only [b, hf])
  · exact routed (f := f) (cut_whole (prf_ex (whole_ex (e := funSpot) (fun _ => rfl) (prf_stem (s := 2 ^ 15) hs) (tolls_le ht)))) (by linarith only [b, hf])
theorem even_routes (ht' : g * (big β / 1088 + 300) ≤ t') (hf' : 2 ^ 29 + 2 ^ 18 + 16 * β + t' ≤ f') :
    Routes (V' := Parts (Fun ⊕ Place)) E (evenPort β f f') evenWay evenSpot (fun z => partOf z.2) (cutCode evenCode) := by
  intro z v ⟨e, hs⟩
  cases e
  have b : 2 * (big β + 2 ^ 13 + 8) + t' + 2 ^ 17 + 300 ≤ f' := by unfold big; linarith only [hf']
  rcases z with ⟨_ | _, (y | ⟨w, y⟩ | ⟨key, w, y⟩) | ⟨t, i, w, y⟩⟩
  · exact routed (f := f') (cut_head (pub_ex (hash_ex (e := evenSpot) (z := Sum.inl (Fun.hash y)) (s := big β + 2 ^ 13) (tolls_le ht') rfl (pub_size hs)))) (by linarith only [b, hf])
  · exact routed (f := f') (cut_head (pub_ex (g_ex (head_ex (e := evenSpot) (z := Sum.inl (Fun.g w y)) (fun _ => rfl)
      (g_stem (s := big β + 2 ^ 13) (pub_size hs)) (tolls_le ht'))))) (by linarith only [b, hf])
  · exact routed (f := f') (cut_head (pub_ex (prf_ex (head_ex (e := evenSpot) (z := Sum.inl (Fun.prf key w y)) (fun _ => rfl)
      (prf_stem (s := big β + 2 ^ 13) (pub_size hs)) (tolls_le ht'))))) (by linarith only [b, hf])
  · exact routed (f := f') (cut_head (place_ex (head_ex (e := evenSpot) (z := Sum.inr (t, i, w, y)) (fun _ => rfl)
      (place_stem (s := big β + 2 ^ 13) hs) (tolls_le ht')))) (by linarith only [b, hf])
  · exact routed (f := f) (cut_whole (pub_ex (hash_ex (e := evenSpot) (z := Sum.inl (Fun.hash y)) (s := 2 ^ 15) (tolls_le ht) rfl (pub_size hs)))) (by linarith only [b, hf])
  · exact routed (f := f) (cut_whole (pub_ex (g_ex (whole_ex (e := evenSpot) (z := Sum.inl (Fun.g w y)) (fun _ => rfl)
      (g_stem (s := 2 ^ 15) (pub_size hs)) (tolls_le ht))))) (by linarith only [b, hf])
  · exact routed (f := f) (cut_whole (pub_ex (prf_ex (whole_ex (e := evenSpot) (z := Sum.inl (Fun.prf key w y)) (fun _ => rfl)
      (prf_stem (s := 2 ^ 15) (pub_size hs)) (tolls_le ht))))) (by linarith only [b, hf])
  · exact routed (f := f) (cut_whole (place_ex (whole_ex (e := evenSpot) (z := Sum.inr (t, i, w, y)) (fun _ => rfl)
      (place_stem (s := 2 ^ 15) hs) (tolls_le ht)))) (by linarith only [b, hf])
end MoulinMajority.Counted.Forgery.Route
