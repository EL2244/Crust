import Model.AK.BoxN
import Model.SB.OpenA
import Model.SB.DJ1
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1}

abbrev RT (K : Kem1) := Table (Call K) Big
section
variable (s : NSt K) (t : Tab (Slot K)) (u : List (Slot K)) (κ : Nat → Made K)
def Nm (n : KN K) : Prop := (n ∈ s.names ∨ look s.lab n ≠ none) ∧ ncls n ≠ none
/-- True values; κ gives the entry of each ciphertext that was made. -/
noncomputable def tv : KN K → Bytes | .val v => v | .base m => bytesOf (κ m).k | n => sumT t (s.parts n) zeros64
noncomputable def whole (n : KN K) (c : KCall K) : Option Big :=
  match look s.cn (n, c) with
  | some m => (t (.junk n c)).map (setCoins · (κ m).m)
  | none => if runCall c ∨ seedCall c then (t (.row n c)).bind fun x => (t (.junk n c)).map (set64 · (x.take 64)) else t (.row n c)
def Owned : Call K → Prop
  | .pub _ => False
  | .key v d => (∃ n, Nm s n ∧ ncls n = cls d ∧ tv s t κ n = v) ∨ ∃ m, (.base m, d) ∈ s.rows ∧ bytesOf (κ m).k = v
def Secret : Slot K → Prop | .hedge _ => True | .row n c => (treeCall c ∧ look s.lab n = none) ∨ s.Shut n | _ => False
structure Core0 (ro : RT K) (o : OSt K) : Prop where
  sec : ∀ n c, Nm s n → ncls n = cls c → look ro (.key (tv s t κ n) c) = whole s t κ n c
  half : ∀ m c, (.base m, c) ∈ s.rows → look ro (.key (bytesOf (κ m).k) c) = t (.row (.base m) c)
  out : ∀ c, ¬ Owned s t κ c → look ro c = t (.plain c)
  inj : ∀ n n', Nm s n → Nm s n' → ncls n = ncls n' → tv s t κ n = tv s t κ n' → n = n'
  lab : ∀ e ∈ s.lab, e.2 = tv s t κ e.1 ∧ ncls e.1 ≠ none ∧ ∀ c m, look s.cn (e.1, c) = some m → look s.opn m = some (κ m)
  ks : ∀ e ∈ s.ks, ∀ n, Nm s n → ncls n = some e.1 → tv s t κ n ≠ e.2
  plain : ∀ v d k, t (.plain (.key v d)) ≠ none → cls d = some k → (k, v) ∈ s.ks
  drawn : ∀ n, Nm s n → (s.parts n).Nodup ∧ ∀ j ∈ s.parts n, t j ≠ none
  both : ∀ n c, (look s.cn (n, c) ≠ none → t (.junk n c) ≠ none) ∧ (Nm s n → runCall c ∨ seedCall c → (t (.row n c) = none ↔ t (.junk n c) = none))
  rows : ∀ e ∈ s.rows, ∃ m, e.1 = .base m ∧ ctOf e.2 = some (κ m).ct ∧ t (.row e.1 e.2) ≠ none ∧ (look s.opn m = none → κ m ∈ o.shut)
  opn : ∀ e ∈ s.opn, e.2 = κ e.1
  tests : ∀ v d ct, t (.plain (.key v d)) ≠ none → ctOf d = some ct → (ct, v) ∈ o.tests
  shut : ∀ e ∈ o.shut, (e.ct, bytesOf e.k) ∉ o.tests
  apart : (∀ c, apartC c → t (.plain c) ≠ none → c ∈ s.apart) ∧ ∀ c c', apartC c → apartC c' → t (.plain c) ≠ none → t (.plain c') ≠ none →
    tk 64 (t (.plain c)) = tk 64 (t (.plain c')) → c = c'
structure Core (ro : RT K) (o : OSt K) : Prop extends Core0 s t κ ro o where
  hid : ∀ n, Nm s n → look s.lab n = none → ∃ j ∈ s.parts n, j ∈ u ∧ Secret s j
end

variable {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {κ : Nat → Made K} {ro : RT K} {o : OSt K} {α : Type} {nk cm : Nat}
  {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat}
noncomputable def ko (K : Kem1) (nk cm : Nat) : Step (OSt K) (OQ K) (OA K) := (kemO K nk cm).step
noncomputable def V (nk cm : Nat) (F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat) (T : NP K α) := von true 1 (ko K nk cm) F T
theorem V_show_some {j x} (h : t j = some x) (f : Big → NP K α) : V nk cm F (sask (.show j) f) t u o = V nk cm F (f x) t (u.filter (· ≠ j)) o := by
  simp only [V, sask, von, h]
theorem V_show_none {j} (h : t j = none) (f : Big → NP K α) :
    V nk cm F (sask (.show j) f) t u o = (unifT Big).E fun x => V nk cm F (f x) (setAt t j (some x)) u o := by simp only [V, sask, von, h]
theorem V_off (l) (f : Big → NP K α) : V nk cm F (sask (.probe false l) f) t u o = V nk cm F (f big0) t u o := by simp [V, sask, von]
theorem V_probe (l) (f : Big → NP K α) {x : Rat} (h1 : x ≤ 1) (h : (∀ e ∈ l, ¬ e.Hit t u) → x ≤ V nk cm F (f big0) t u o) :
    x ≤ V nk cm F (sask (.probe true l) f) t u o := by
  simp only [V, sask, von]; split
  · exact h1
  · rename_i c; exact h fun e he z => c ⟨trivial, e, he, z⟩
theorem V_draw_some {j} (h : t j ≠ none) (f : Big → NP K α) : V nk cm F (sask (.draw true j) f) t u o = V nk cm F (f big0) t u o := by
  simp only [V, sask, von]; rw [if_neg fun z => h z.2]
theorem V_draw_none {j} (h : t j = none) (f : Big → NP K α) :
    V nk cm F (sask (.draw true j) f) t u o = (unifT Big).E fun x => V nk cm F (f big0) (setAt t j (some x)) (j :: u) o := by
  simp only [V, sask, von]; rw [if_pos ⟨trivial, h⟩]

theorem sumT_set {j} (l : List (Slot K)) (h : j ∉ l) (x v) : sumT (setAt t j x) l v = sumT t l v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumT, List.foldr_cons] at ih ⊢
    rw [ih fun z => h (List.mem_cons_of_mem _ z), setAt_ne _ _ fun z : a = j => h (z ▸ List.mem_cons_self)]
theorem sumT_move (l : List (Slot K)) (a v : Bytes) : sumT t l (xorB a v) = xorB a (sumT t l v) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [sumT, List.foldr_cons] at ih ⊢
    rw [ih, ← xorB_assoc_o, ← xorB_assoc_o, xorB_comm a]
theorem sumT_twice (l : List (Slot K)) (h : ∀ j ∈ l, t j ≠ none) {v : Bytes} (hv : v.length = 64) : sumT t l (sumT t l v) = v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 (h a List.mem_cons_self)
    show xorB _ (sumT t l (xorB _ (sumT t l v))) = v
    rw [sumT_move, ih fun j z => h j (List.mem_cons_of_mem _ z), xorB_back_o (by rw [e, hv]; exact take_length ..)]
theorem sumT_erase {j} {l : List (Slot K)} (h : j ∈ l) (v) : sumT t l v = xorB (tk 64 (t j)) (sumT t (l.erase j) v) := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases c : a = j
    · subst c; rw [List.erase_cons_head]; rfl
    · rw [List.erase_cons_tail (by simpa using c)]
      show xorB _ (sumT t l v) = xorB _ (xorB _ (sumT t (l.erase j) v))
      rw [ih ((List.mem_cons.1 h).resolve_left (Ne.symm c)), ← xorB_assoc_o, ← xorB_assoc_o, xorB_comm (tk 64 (t a))]
/-- A sum with a hidden slot that equals v is a hit. -/
theorem tries_hit {l : List (Slot K)} (hn : l.Nodup) (hd : ∀ j ∈ l, t j ≠ none) {j} (hj : j ∈ l) (hu : j ∈ u) :
    ∃ e ∈ tries l (sumT t l zeros64), e.Hit t u := by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 (hd j hj)
  refine ⟨_, List.mem_map_of_mem hj, hu, fun t' y => sumT_set _ (fun z => ((hn.mem_erase_iff).1 z).1 rfl) _ _, x, e, ?_⟩
  show x.take 64 = sumT t (l.erase j) (sumT t l zeros64)
  rw [sumT_erase hj zeros64, sumT_move, sumT_twice _ (fun i z => hd i (List.mem_of_mem_erase z)) zeros_isB.1, e]
  exact (xorB_zeros_o (take_length ..)).symm
theorem tv_named {n : KN K} (h : ncls n ≠ none) : tv s t κ n = sumT t (s.parts n) zeros64 := by
  cases n <;> first | rfl | exact absurd rfl h
theorem Core.tv_set (H : Core s t u κ ro o) {j} (h : t j = none) (x) {n} (hn : Nm s n) : tv s (setAt t j x) κ n = tv s t κ n := by
  rw [tv_named hn.2, tv_named hn.2, sumT_set _ fun z => (H.drawn n hn).2 j z h]
theorem Core.owned_set (H : Core s t u κ ro o) {j} (h : t j = none) (x) (c) : Owned s (setAt t j x) κ c ↔ Owned s t κ c := by
  cases c with
  | pub c => exact Iff.rfl
  | key v d => exact or_congr (exists_congr fun n => and_congr_right fun hn => by rw [H.tv_set h x hn]) Iff.rfl
theorem set_ne {j i} {x : Big} (h : t i ≠ none) : setAt t j (some x) i ≠ none := by unfold setAt; split <;> simp_all
theorem Core.shown (H : Core s t u κ ro o) {j} (h : ¬ Secret s j) : Core s t (u.filter (· ≠ j)) κ ro o :=
  { H with hid := fun n a b => let ⟨i, c, d, e⟩ := H.hid n a b
      ⟨i, c, List.mem_filter.2 ⟨d, decide_eq_true fun z : i = j => h (z ▸ e)⟩, e⟩ }
/-- A new plain row on both sides. -/
theorem Core.newPlain (H : Core s t u κ ro o) {c} (h : t (.plain c) = none) (ho : ¬ Owned s t κ c) (x : Big) (ap : List (Call K))
    (hk : ∀ v d, c = .key v d → (∀ k, cls d = some k → (k, v) ∈ s.ks) ∧ ∀ ct, ctOf d = some ct → (ct, v) ∈ o.tests)
    (ha : (∀ d ∈ s.apart, d ∈ ap) ∧ (apartC c → c ∈ ap ∧ ∀ d ∈ s.apart, d ≠ c → x.take 64 ≠ tk 64 (t (.plain d)))) :
    Core { s with apart := ap } (setAt t (.plain c) (some x)) u κ ((c, x) :: ro) o := by
  have e : ∀ {n}, Nm s n → tv { s with apart := ap } (setAt t (.plain c) (some x)) κ n = tv s t κ n := fun hn => H.tv_set h _ hn
  have r : ∀ n d, setAt t (.plain c) (some x) (.row n d) = t (.row n d) := fun _ _ => setAt_ne _ _ nofun
  have g : ∀ n d, setAt t (.plain c) (some x) (.junk n d) = t (.junk n d) := fun _ _ => setAt_ne _ _ nofun
  have p : ∀ d, d ≠ c → setAt t (.plain c) (some x) (.plain d) = t (.plain d) := fun _ z => setAt_ne _ _ fun y => z (Slot.plain.inj y)
  refine ⟨⟨fun n d hn hc => ?_, fun m d hm => ?_, fun d hd => ?_, fun n n' a b y z => H.inj n n' a b y (by rwa [e a, e b] at z),
    fun y hy => ?_, fun y hy n a b => by rw [e a]; exact H.ks y hy n a b, fun v d k a b => ?_,
    fun n a => ⟨(H.drawn n a).1, fun j z => set_ne ((H.drawn n a).2 j z)⟩, fun n d => by rw [r, g]; exact H.both n d,
    fun y hy => by rw [r]; exact H.rows y hy, H.opn, fun v d ct a b => ?_, H.shut, fun d a b => ?_, fun d d' a b y z w => ?_⟩, H.hid⟩
  · rw [e hn, D.look_cons, if_neg fun z => ho (by rw [z]; exact .inl ⟨n, hn, hc, rfl⟩), H.sec n d hn hc]
    simp only [whole, r, g]
  · rw [D.look_cons, if_neg fun z => ho (by rw [z]; exact .inr ⟨m, hm, rfl⟩), r]; exact H.half m d hm
  · rw [D.look_cons]; split
    · rename_i z; rw [← z, setAt_self]
    · rename_i z; rw [p d (Ne.symm z)]; exact H.out d fun y => hd ((H.owned_set h _ d).2 y)
  · have := H.lab y hy; exact ⟨by rw [e ⟨.inr (J.look_of_mem hy), this.2.1⟩]; exact this.1, this.2⟩
  · by_cases z : Call.key v d = c
    · exact (hk v d z.symm).1 k b
    · exact H.plain v d k (by rwa [p _ z] at a) b
  · by_cases z : Call.key v d = c
    · exact (hk v d z.symm).2 ct b
    · exact H.tests v d ct (by rwa [p _ z] at a) b
  · by_cases z : d = c
    · exact z ▸ (ha.2 (z ▸ a)).1
    · exact ha.1 d (H.apart.1 d a (by rwa [p _ z] at b))
  · by_cases q : d = c <;> by_cases q' : d' = c
    · rw [q, q']
    · rw [q, setAt_self, p _ q'] at w; rw [p _ q'] at z; exact absurd w ((ha.2 (q ▸ a)).2 d' (H.apart.1 d' b z) q')
    · rw [q', setAt_self, p _ q] at w; rw [p _ q] at y; exact absurd w.symm ((ha.2 (q' ▸ b)).2 d (H.apart.1 d a y) q)
    · rw [p _ q, p _ q'] at w; rw [p _ q] at y; rw [p _ q'] at z; exact H.apart.2 d d' a b y z w

end E2E.AK
