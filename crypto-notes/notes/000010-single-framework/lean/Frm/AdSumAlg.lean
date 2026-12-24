import Frm.AdSum
namespace Frm.Ad.Sum
open Classical Lean.Grind
set_option linter.unusedSectionVars false
variable {Pt L N X O M : Type} [IntModule N] [IntModule X] [IntModule O] [IntModule M]

theorem net_add (W : List Pt) (Q R : Pt → Pt → M) (i : Pt) : net W (fun a b => Q a b + R a b) i = net W Q i + net W R i := by
  unfold net; induction W with
  | nil => simp only [List.foldr]; grind
  | cons j W ih => simp only [List.foldr]; rw [ih]; grind
theorem net_sub (W : List Pt) (Q R : Pt → Pt → M) (i : Pt) : net W (fun a b => Q a b - R a b) i = net W Q i - net W R i := by
  unfold net; induction W with
  | nil => simp only [List.foldr]; grind
  | cons j W ih => simp only [List.foldr]; rw [ih]; grind
theorem net_zero (W : List Pt) (i : Pt) : net W (fun _ _ => (0 : M)) i = 0 := by
  unfold net; induction W with
  | nil => rfl
  | cons j W ih => simp only [List.foldr]; rw [ih]; grind
theorem net_split (W : List Pt) (Q : Pt → Pt → M) (i : Pt) :
    net W Q i = W.foldr (fun j a => Q i j + a) 0 - W.foldr (fun j a => Q j i + a) 0 := by
  unfold net; induction W with
  | nil => simp only [List.foldr]; grind
  | cons j W ih => simp only [List.foldr]; rw [ih]; grind
theorem sum_one (W : List Pt) (hW : W.Nodup) (p : Prop) (b : Pt) (y : M) (f : Pt → M) (hf : ∀ j, f j = if p ∧ j = b then y else 0) :
    W.foldr (fun j a => f j + a) 0 = if p ∧ b ∈ W then y else 0 := by
  induction W with
  | nil => simp only [List.foldr, List.not_mem_nil, and_false, if_false]
  | cons j W ih =>
    have hj := (List.nodup_cons.1 hW).1
    simp only [List.foldr]; rw [ih (List.nodup_cons.1 hW).2, hf]
    clear ih hf
    by_cases h1 : p
    · by_cases h2 : j = b
      · subst h2; simp only [h1, hj, List.mem_cons, true_or, and_self, and_false, if_true, if_false]; grind
      · have : (b ∈ j :: W) ↔ b ∈ W := by simp [Ne.symm h2]
        simp only [h1, h2, this, and_false, if_false]; grind
    · simp only [h1, false_and, if_false]; grind
theorem net_one' (W : List Pt) (hW : W.Nodup) (a b : Pt) (y : M) (i : Pt) :
    net W (one a b y) i = (if i = a ∧ b ∈ W then y else 0) - if i = b ∧ a ∈ W then y else 0 := by
  rw [net_split, sum_one W hW (i = a) b y (one a b y i) fun _ => rfl,
    sum_one W hW (i = b) a y (fun j => one a b y j i) fun j => by simp only [one, and_comm]]
theorem net_one {W : List Pt} (hW : W.Nodup) {a b : Pt} (ha : a ∈ W) (hb : b ∈ W) (y : M) (i : Pt) :
    net W (one a b y) i = (if i = a then y else 0) - if i = b then y else 0 := by
  rw [net_one' W hW]; simp only [ha, hb, and_true]

noncomputable def star (e : Pt) (y : Pt → M) : Pt → Pt → M := fun a b => if a = e then y b else 0
theorem net_star {W : List Pt} (hW : W.Nodup) {e : Pt} (he : e ∈ W) (y : Pt → M) (i : Pt) :
    net W (star e y) i = (if i = e then W.foldr (fun j a => y j + a) 0 else 0) - y i := by
  rw [net_split, sum_one W hW True e (y i) (fun j => star e y j i) fun j => by simp only [star, true_and]]
  simp only [he, and_self, if_true]; congr 1
  by_cases h : i = e
  · simp only [star, h, if_true]
  · rw [if_neg h, sum_one W hW False e 0 (star e y i) fun j => by simp only [star, h, false_and, if_false]]; simp

variable (P : Par Pt L N X O)
theorem ψ_zero (l : L) (i) : P.ψ l i 0 = 0 := by
  have := P.add l i 0 0; rw [show (0 : X) + 0 = 0 by grind] at this; grind
theorem ψ_sub (l : L) (i) (a b : X) : P.ψ l i (a - b) = P.ψ l i a - P.ψ l i b := by
  have := P.add l i (a - b) b; rw [show a - b + b = a by grind] at this; grind
theorem sh_sub (a b : N) (i) : P.sh (a - b) i = P.sh a i - P.sh b i := by
  have := P.shAdd (a - b) b i; rw [show a - b + b = a by grind] at this; grind
theorem safe_nil : Safe P [] := ⟨fun _ => ⟨0, fun _ h => nomatch h⟩, fun l => ⟨P.z l, P.mem l, List.not_mem_nil⟩⟩
theorem Safe.mono {c c' : List Pt} (h : Safe P c') (s : c ⊆ c') : Safe P c :=
  ⟨fun x => let ⟨κ, e⟩ := h.1 x; ⟨κ, fun j a => e j (s a)⟩, fun l => let ⟨j, a, b⟩ := h.2 l; ⟨j, a, fun x => b (s x)⟩⟩

theorem hd_ok {c : List Pt} (h : Safe P c) (l) : hd P c l ∈ P.W l ∧ hd P c l ∉ c := by
  unfold hd
  cases e : (P.W l).find? fun j => j ∉ c with
  | none => obtain ⟨j, a, b⟩ := h.2 l; exact absurd (List.find?_eq_none.1 e j a) (by simpa using b)
  | some j => exact ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
theorem last_ok {c : List Pt} (h : Safe P c) (K : List (Pt × L)) (l : L) :
    last P c K l ∈ P.W l ∧ last P c K l ∉ c ∧ ((last P c K l, l) ∈ K → Done P c K l) := by
  unfold last
  cases e : (P.W l).find? fun j => j ∉ c ∧ (j, l) ∉ K with
  | none =>
    refine ⟨(hd_ok P h l).1, (hd_ok P h l).2, fun _ => ⟨fun j a b => ?_, h.2 l⟩⟩
    have := List.find?_eq_none.1 e j a
    simpa [b] using this
  | some j =>
    have := List.find?_some e
    simp only [decide_eq_true_eq] at this
    exact ⟨List.mem_of_find?_eq_some e, this.1, fun x => absurd x this.2⟩

noncomputable def hide (c : List Pt) (x : X) : N := if h : ∃ κ, ∀ j ∈ c, P.sh κ j + P.base j x = 0 then choose h else 0
noncomputable def tt (c : List Pt) (x : X) (i : Pt) : X := P.sh (hide P c x) i + P.base i x
theorem tt_zero {c : List Pt} (h : Safe P c) (x : X) {j} (hj : j ∈ c) : tt P c x j = 0 := by
  unfold tt hide; rw [dif_pos (h.1 x)]; exact choose_spec (h.1 x) j hj
noncomputable def off (x : X) (c : List Pt) (car : L → Pt) : U Pt L N O := (hide P c x, fun l => star (car l) fun i => P.ψ l i (tt P c x i))
theorem net_off (c : List Pt) {car : L → Pt} (x : X) {l} (h : car l ∈ P.W l) (i) : net (P.W l) ((off P x c car).2 l) i =
    (if i = car l then P.φ l x else 0) - P.ψ l i (tt P c x i) := by
  simp only [off]; rw [net_star (P.nodup l) h]; simp only [tt]; rw [P.recover]
theorem off_out {c : List Pt} (h : Safe P c) (x : X) {car : L → Pt} {l j} (hj : j ∈ c) (n : j ≠ car l) (k) :
    (off P x c car).2 l j k = 0 ∧ (off P x c car).2 l k j = 0 := by
  simp only [off, star, if_neg n, tt_zero P h x hj, ψ_zero, ite_self, and_self]
def U.sub (u v : U Pt L N O) : U Pt L N O := (u.1 - v.1, fun l i j => u.2 l i j - v.2 l i j)
theorem U.ext' {u v : U Pt L N O} (h1 : u.1 = v.1) (h2 : ∀ l i j, u.2 l i j = v.2 l i j) : u = v :=
  Prod.ext h1 (funext fun l => funext fun i => funext (h2 l i))
noncomputable def known (x : X) (c : List Pt) (K : List (Pt × L)) (l : L) : Option O := if Done P c K l then some (P.φ l x) else none

theorem share_off (c car) (u : U Pt L N O) (x : X) (i : Pt) : share P (u.add (off P x c car)) x i = P.sh u.1 i + tt P c x i := by
  simp only [share, U.add, off, tt]; rw [P.shAdd]; grind
theorem msg_off (c : List Pt) {car : L → Pt} (u : U Pt L N O) (x : X) (i : Pt) {l : L} (h : car l ∈ P.W l) :
    msg P (u.add (off P x c car)) x i l = P.ψ l i (P.sh u.1 i) + net (P.W l) (u.2 l) i + if i = car l then P.φ l x else 0 := by
  have := net_off P c x h i
  rw [msg, share_off, P.add]
  simp only [U.add]; rw [net_add, this]; grind
theorem one_out {a b j k : Pt} (y : M) (h : j ≠ a ∧ j ≠ b) : one a b y j k = 0 ∧ one a b y k j = 0 := by
  simp [one, h.1, h.2]

/-- The corrupt set at the last call, and for each label the corrupt set and the log at the last call on it. -/
abbrev Seen (Pt L : Type) := List Pt × (L → List Pt × List (Pt × L))
noncomputable def cars (p : Seen Pt L) (l : L) : Pt := last P (p.2 l).1 (p.2 l).2 l
noncomputable def Seen.next (p : Seen Pt L) (c : List Pt) (K : List (Pt × L)) (o : Option L) : Seen Pt L :=
  (c, fun l => if o = some l then (c, K) else p.2 l)
def Seen.Before (p : Seen Pt L) (c : List Pt) (K : List (Pt × L)) : Prop := p.1 ⊆ c ∧ ∀ l, (p.2 l).1 ⊆ p.1 ∧ (p.2 l).2 ⊆ K
theorem Seen.Before.next {p : Seen Pt L} {c K} (h : p.Before c K) (o) : (p.next c K o).Before c K :=
  ⟨fun _ m => m, fun l => by
    simp only [Seen.next]; split
    · exact ⟨fun _ m => m, fun _ m => m⟩
    · exact ⟨fun _ m => h.1 ((h.2 l).1 m), (h.2 l).2⟩⟩
def Keeps (p : Seen Pt L) (δ : U Pt L N O) : Prop :=
  (∀ j ∈ p.1, P.sh δ.1 j = 0) ∧ ∀ l, (∀ j ∈ (p.2 l).1, ∀ k, δ.2 l j k = 0 ∧ δ.2 l k j = 0) ∧
    ∀ i, (i, l) ∈ (p.2 l).2 → P.ψ l i (P.sh δ.1 i) + net (P.W l) (δ.2 l) i = 0
theorem Keeps.before {p : Seen Pt L} {c K o δ} (h : Keeps P (p.next c K o) δ) (b : p.Before c K) : Keeps P p δ :=
  ⟨fun j a => h.1 j (b.1 a), fun l => by
    have := h.2 l
    simp only [Seen.next] at this; split at this
    · exact ⟨fun j a => this.1 j (b.1 ((b.2 l).1 a)), fun i a => this.2 i ((b.2 l).2 a)⟩
    · exact this⟩
noncomputable def move (x : X) (p : Seen Pt L) (c : List Pt) (K : List (Pt × L)) (o : Option L) : U Pt L N O :=
  (0, fun l => if o = some l then one (cars P p l) (last P c K l) ((known P x c K l).getD 0) else fun _ _ => 0)
noncomputable def rest (x : X) (p : Seen Pt L) (c : List Pt) (K : List (Pt × L)) (o : Option L) : U Pt L N O :=
  ((off P x p.1 (cars P p)).sub (off P x c (cars P (p.next c K o)))).sub (move P x p c K o)
theorem rest_keeps (x : X) {p : Seen Pt L} {c K} (h : Safe P c) (b : p.Before c K) (o) : Keeps P p (rest P x p c K o) := by
  have h0 : Safe P p.1 := h.mono P b.1
  have nq : ∀ i, P.sh (rest P x p c K o).1 i = tt P p.1 x i - tt P c x i := fun i => by
    show P.sh (hide P p.1 x - hide P c x - 0) i = _
    rw [show hide P p.1 x - hide P c x - 0 = hide P p.1 x - hide P c x by grind, sh_sub]; simp only [tt]; grind
  refine ⟨fun j hj => ?_, fun l => ?_⟩
  · rw [nq, tt_zero P h0 x hj, tt_zero P h x (b.1 hj)]; grind
  obtain ⟨h1, h2⟩ := b.2 l
  have b0 : cars P p l ∈ _ ∧ cars P p l ∉ _ ∧ ((cars P p l, l) ∈ _ → _) := last_ok P (h0.mono P h1) (p.2 l).2 l
  have b1 := last_ok P h K l
  by_cases e : o = some l
  · have cn : cars P (p.next c K o) l = last P c K l := by simp only [cars, Seen.next, e, if_true]
    refine ⟨fun j hj k => ?_, fun i ha => ?_⟩
    · have n1 : j ≠ cars P p l := fun e => b0.2.1 (e ▸ hj)
      have n2 : j ≠ last P c K l := fun e => b1.2.1 (e ▸ b.1 (h1 hj))
      have a0 := off_out P h0 x (h1 hj) n1 k; have a1 := off_out P h x (b.1 (h1 hj)) (cn ▸ n2) k
      simp only [rest, U.sub, move, if_pos e, a0.1, a0.2, a1.1, a1.2, (one_out _ ⟨n1, n2⟩).1, (one_out _ ⟨n1, n2⟩).2]
      grind
    · rw [nq, ψ_sub]
      simp only [rest, U.sub, move, if_pos e]
      rw [net_sub, net_sub, net_off P _ x b0.1, net_off P _ x (cn ▸ b1.1), net_one (P.nodup l) b0.1 b1.1, cn]
      unfold known
      by_cases d : Done P c K l
      · rw [if_pos d]; simp only [Option.getD_some]; grind
      · have n1 : i ≠ cars P p l := fun e => d ⟨fun j a z => h2 ((b0.2.2 (e ▸ ha)).1 j a fun w => z (b.1 (h1 w))), h.2 l⟩
        have n2 : i ≠ last P c K l := fun e => d (b1.2.2 (h2 (e ▸ ha)))
        rw [if_neg d]; simp only [if_neg n1, if_neg n2]; grind
  · have cn : cars P (p.next c K o) l = cars P p l := by simp only [cars, Seen.next, e, if_false]
    refine ⟨fun j hj k => ?_, fun i _ => ?_⟩
    · have n1 : j ≠ cars P p l := fun e => b0.2.1 (e ▸ hj)
      have a0 := off_out P h0 x (h1 hj) n1 k; have a1 := off_out P h x (b.1 (h1 hj)) (cn ▸ n1) k
      simp only [rest, U.sub, move, if_neg e, a0.1, a0.2, a1.1, a1.2]
      grind
    · rw [nq, ψ_sub]
      simp only [rest, U.sub, move, if_neg e]
      rw [net_sub, net_sub, net_off P _ x b0.1, net_off P _ x (cn ▸ b0.1), net_zero, cn]; grind

end Frm.Ad.Sum
