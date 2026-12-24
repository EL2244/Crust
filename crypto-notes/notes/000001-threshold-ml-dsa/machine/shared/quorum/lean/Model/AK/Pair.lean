import Model.AK.Call
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {κ : Nat → Made K} {ro : RT K} {o : OSt K} {α : Type} {nk cm : Nat}
  {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat}

theorem meet_hit {a b : List (Slot K)} (hn : a.Nodup) (hd : ∀ j ∈ a, t j ≠ none) {j} (hj : j ∈ a) (hb : j ∉ b) (hu : j ∈ u)
    (e : sumT t a zeros64 = sumT t b zeros64) : ∃ x ∈ meet a b, x.Hit t u := by
  obtain ⟨y, hy, _, _, x, h1, h2⟩ := tries_hit (u := [j]) hn hd hj List.mem_cons_self
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
  obtain rfl : i = j := List.mem_singleton.1 ‹_›
  refine ⟨_, List.mem_map_of_mem hj, hu, fun t' y => ?_, x, h1, h2.trans (congrArg (sumT t (a.erase i)) e)⟩
  show sumT _ _ (sumT _ _ _) = _
  rw [sumT_set _ hb, sumT_set _ fun z => ((hn.mem_erase_iff).1 z).1 rfl]
/-- A hidden slot that only one of the two names reads. -/
def Apart (s : NSt K) (u : List (Slot K)) (n m : KN K) : Prop := ∃ j ∈ u, (j ∈ s.parts n ∧ j ∉ s.parts m) ∨ (j ∈ s.parts m ∧ j ∉ s.parts n)
/-- **A new name**: a draw, or a pair with a shut half. -/
theorem born_sim (H : Core s t u κ ro o) {n} (hc : ncls n ≠ none) (hd : (s.parts n).Nodup ∧ ∀ j ∈ s.parts n, t j ≠ none)
    (hh : ∃ j ∈ s.parts n, j ∈ u ∧ Secret s j) (hs : ∀ m, Nm s m → ncls m = ncls n → Apart s u n m ∨ tv s t κ n ≠ tv s t κ m)
    (hf : ∀ c, t (.row n c) = none ∧ t (.junk n c) = none) {x : Rat} (h1 : x ≤ 1) {g : NSt K → NP K α}
    (N : Core (s.push n) t u κ ro o → x ≤ V nk cm F (g s) t u o) : x ≤ V nk cm F (born s n g) t u o := by
  refine V_probe _ _ h1 fun nh => ?_
  rw [V_off]
  have k1 : ∀ e ∈ s.ks, tv s t κ n ≠ e.2 := fun e he z => by
    obtain ⟨j, j1, j2, _⟩ := hh
    obtain ⟨y, e1, e2⟩ := tries_hit hd.1 hd.2 j1 j2
    rw [← tv_named (κ := κ) hc, z] at e1
    exact nh y (List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, e1⟩)) e2
  have k2 : ∀ m, Nm s m → ncls m = ncls n → tv s t κ n ≠ tv s t κ m := fun m a b z => (hs m a b).elim (fun ⟨j, j1, j2⟩ => by
    have mm : m ∈ s.names ++ s.lab.map (·.1) := a.1.elim (List.mem_append_left _) fun y =>
      let ⟨_, w⟩ := look_mem y; List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) w)
    rw [tv_named hc, tv_named a.2] at z
    rcases j2 with j2 | j2
    · obtain ⟨y, e1, e2⟩ := meet_hit hd.1 hd.2 j2.1 j2.2 j1 z
      exact nh y (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, mm, List.mem_append_left _ e1⟩)) e2
    · obtain ⟨y, e1, e2⟩ := meet_hit (H.drawn m a).1 (H.drawn m a).2 j2.1 j2.2 j1 z.symm
      exact nh y (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, mm, List.mem_append_right _ e1⟩)) e2) fun y => y z
  have nm : ∀ {m}, Nm (s.push n) m → Nm s m ∨ m = n := fun h => h.1.elim (fun y => (List.mem_append.1 y).imp
    (fun z => ⟨.inl z, h.2⟩) List.mem_singleton.1) fun y => .inl ⟨.inr y, h.2⟩
  refine N { H with
    sec := fun m c a b => (nm a).elim (fun y => H.sec m c y b) fun y => ?_, out := fun c y => H.out c fun z => y ?_
    inj := fun m m' a b y z => ?_, ks := fun e y m a b => (nm a).elim (fun z => H.ks e y m z b) fun z => z ▸ k1 e y
    drawn := fun m a => (nm a).elim (H.drawn m) fun z => z ▸ hd, hid := fun m a b => (nm a).elim (fun z => H.hid m z b) fun z => z ▸ hh
    both := fun m c => ⟨(H.both m c).1, fun a b => (nm a).elim (fun z => (H.both m c).2 z b) fun z => by rw [z, (hf c).1, (hf c).2]⟩ }
  · subst y
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (b ▸ hc : cls c ≠ none)
    have w : whole (s.push m) t κ m c = none := by
      unfold whole; rw [(hf c).1, (hf c).2]; split
      · rfl
      · split <;> rfl
    rw [w]
    show look ro (.key (tv s t κ m) c) = none
    rw [H.out (.key (tv s t κ m) c) fun z => Or.elim z (fun ⟨m', p, q, r⟩ => k2 m' p (q.trans b.symm) r.symm) fun ⟨m', p, _⟩ => by
      obtain ⟨_, _, r, _⟩ := H.rows _ p; rw [cls_ct r] at hk; cases hk]
    exact Classical.byContradiction fun z => k1 _ (H.plain _ c k z hk) rfl
  · cases c with
    | pub => exact z
    | key v d => exact z.imp (fun ⟨m, p, q⟩ => ⟨m, ⟨p.1.imp (List.mem_append_left _) id, p.2⟩, q⟩) id
  · rcases nm a with p | p <;> rcases nm b with q | q
    · exact H.inj m m' p q y z
    · subst q; exact absurd z.symm (k2 m p y)
    · subst p; exact absurd z (k2 m' q y.symm)
    · rw [p, q]
/-- Shut halves of names have their rows, and a call names one ciphertext. -/
structure Wf (s : NSt K) (t : Tab (Slot K)) : Prop where
  half : ∀ a b i j cx lo hi, Nm s (.pair a b i j cx lo hi) →
    (s.Shut a → (a, .pair i j cx lo hi) ∈ s.rows) ∧ (s.Shut b → (b, .pair j i cx lo hi) ∈ s.rows)
  back : ∀ m c, t (.row (.base m) c) ≠ none → (.base m, c) ∈ s.rows
theorem find_congr {β : Type} {l : List β} {p q : β → Bool} (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.find?_cons, h a List.mem_cons_self, ih fun x y => h x (List.mem_cons_of_mem _ y)]
theorem pslot_row {a c} (h : s.Shut a) (v d) : NSt.pslot { s with rows := (a, c) :: s.rows } v d = s.pslot v d := by
  unfold NSt.pslot; congr 1
  refine find_congr fun e he => decide_eq_decide.2 (and_congr_right fun _ => ⟨fun y => (List.mem_cons.1 y).resolve_left fun z => ?_, List.mem_cons_of_mem _⟩)
  obtain ⟨m, p, q⟩ := h
  rw [p] at z; cases z; exact J.look_of_mem he q
theorem hslot_row {a c} (h : s.Shut a) {b d} (hb : s.Shut b → (b, d) ∈ s.rows) :
    NSt.hslot { s with rows := (a, c) :: s.rows } b d = s.hslot b d := by
  unfold NSt.hslot; rw [pslot_row h]
  by_cases y : (b, d) ∈ s.rows
  · rw [if_pos y, if_pos (List.mem_cons_of_mem _ y)]
  · rw [if_neg y, if_neg fun z => (List.mem_cons.1 z).elim (fun w => y (hb (by cases w; exact h))) y]; rfl
theorem parts_row (W : Wf s t) {a c} (h : s.Shut a) {n} (hn : Nm s n) : NSt.parts { s with rows := (a, c) :: s.rows } n = s.parts n := by
  cases n <;> first | rfl | skip
  simp only [NSt.parts]; rw [hslot_row h (W.half _ _ _ _ _ _ _ hn).1, hslot_row h (W.half _ _ _ _ _ _ _ hn).2]
/-- **A half under a shut key** is a new hidden row on both sides. -/
theorem Core.newHalf (H : Core s t u κ ro o) (W : Wf s t) {m c} (hm : look s.opn m = none) (hs : κ m ∈ o.shut) (hc : ctOf c = some (κ m).ct)
    (h0 : (.base m, c) ∉ s.rows) (uq : ∀ m', (.base m', c) ∈ s.rows → m' = m) (x : Big) :
    look ro (.key (bytesOf (κ m).k) c) = none ∧ t (.row (.base m) c) = none ∧ Core { s with rows := (.base m, c) :: s.rows }
      (setAt t (.row (.base m) c) (some x)) (.row (.base m) c :: u) κ ((.key (bytesOf (κ m).k) c, x) :: ro) o := by
  have sh : s.Shut (.base m) := ⟨m, rfl, hm⟩
  have t0 : t (.row (.base m) c) = none := Classical.byContradiction fun z => h0 (W.back m c z)
  have no : ¬ Owned s t κ (.key (bytesOf (κ m).k) c) := fun z =>
    z.elim (fun ⟨n, a, b, _⟩ => a.2 (b.trans (cls_ct hc))) fun ⟨m', a, _⟩ => h0 (uq m' a ▸ a)
  have e : ∀ {n}, Nm s n → tv { s with rows := (.base m, c) :: s.rows } (setAt t (.row (.base m) c) (some x)) κ n = tv s t κ n := fun hn => by
    rw [tv_named hn.2, parts_row W sh hn, ← tv_named (κ := κ) hn.2, H.tv_set t0 _ hn]
  have p : ∀ d, setAt t (.row (.base m) c) (some x) (.plain d) = t (.plain d) := fun _ => setAt_ne _ _ nofun
  have g : ∀ n d, setAt t (.row (.base m) c) (some x) (.junk n d) = t (.junk n d) := fun _ _ => setAt_ne _ _ nofun
  have r : ∀ {n} d, Nm s n → setAt t (.row (.base m) c) (some x) (.row n d) = t (.row n d) := fun _ a =>
    setAt_ne _ _ fun z => ncls_base a.2 m (Slot.row.inj z).1
  refine ⟨(H.out _ no).trans (Classical.byContradiction fun z => H.shut _ hs (H.tests _ c _ z hc)), t0, ⟨fun n d a b => ?_, fun m' d a => ?_,
    fun d y => ?_, fun n n' a b y z => H.inj n n' a b y (by rwa [e a, e b] at z), fun y hy => ?_,
    fun y hy n a b => by rw [e a]; exact H.ks y hy n a b, fun v d k a => H.plain v d k (by rwa [p] at a),
    fun n a => by rw [parts_row W sh a]; exact ⟨(H.drawn n a).1, fun j z => set_ne ((H.drawn n a).2 j z)⟩,
    fun n d => ⟨by rw [g]; exact (H.both n d).1, fun a => by rw [g, r d a]; exact (H.both n d).2 a⟩, fun y hy => ?_, H.opn,
    fun v d ct a => H.tests v d ct (by rwa [p] at a), H.shut, by simp only [p]; exact H.apart⟩, fun n a b => ?_⟩
  · rw [e a, D.look_cons, if_neg fun z => no (by rw [z]; exact .inl ⟨n, a, b, rfl⟩), H.sec n d a b]
    simp only [whole, g, r d a]
  · rcases List.mem_cons.1 a with z | z
    · cases z; rw [D.look_cons, if_pos rfl, setAt_self]
    · rw [D.look_cons, if_neg fun w => no (by rw [w]; exact .inr ⟨m', z, rfl⟩), H.half m' d z]
      exact (setAt_ne _ _ fun w => h0 (by cases w; exact z)).symm
  · rw [D.look_cons, if_neg fun w => y (by rw [← w]; exact .inr ⟨m, List.mem_cons_self, rfl⟩), p]
    refine H.out d fun z => y ?_
    cases d with
    | pub => exact z
    | key v d => exact z.imp (fun ⟨n, a, b, w⟩ => ⟨n, a, b, (e a).trans w⟩) fun ⟨m', a, b⟩ => ⟨m', List.mem_cons_of_mem _ a, b⟩
  · have := H.lab y hy; exact ⟨by rw [e ⟨.inr (J.look_of_mem hy), this.2.1⟩]; exact this.1, this.2⟩
  · rcases List.mem_cons.1 hy with z | z
    · subst z; exact ⟨m, rfl, hc, by rw [setAt_self]; nofun, fun _ => hs⟩
    · exact let ⟨m', a, b, w, q⟩ := H.rows y z; ⟨m', a, b, set_ne w, q⟩
  · obtain ⟨j, j1, j2, j3⟩ := H.hid n a b
    exact ⟨j, by rw [parts_row W sh a]; exact j1, List.mem_cons_of_mem _ j2, j3⟩

end E2E.AK
