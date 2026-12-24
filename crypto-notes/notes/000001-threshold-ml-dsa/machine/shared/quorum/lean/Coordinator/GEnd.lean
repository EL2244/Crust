import Coordinator.GTrue
import Coordinator.GFair
import Coordinator.GLedger
import Coordinator.GList
import Coordinator.GReplay
/-! The end theorem on batches with false places. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}

def State (o : Ops) (x : Mixed) (n : Nat) : Prop := ∀ i, x.hon i → Speaks x.c.R n i → (n ≤ 20 ∧ ∃ t, Sat o x n i (proc o x n i) t) ∨
  (n = 21 ∧ x.msg o n i = [] ∧ x.told o n i = [] ∧ UpS x.c.U (proc o x n i) ∧ (proc o x n i).th = (x.rs o n).th ∧
    (proc o x n i).rid = some (x.rs o 2).rid) ∨ 3 ≤ n ∧ ∃ j, Denied o x (n - 1) i j
theorem State.long (h : State o x n) (a : x.hon i) (s : Speaks x.c.R n i) (l : 1 < (x.msg o n i).length) : n ≤ 20 ∧ ∃ t, Sat o x n i (proc o x n i) t := by
  rcases h i a s with k | ⟨-, k, -⟩ | ⟨z, j, k, -⟩
  · exact k
  · rw [k] at l; cases l
  · rw [show n - 1 + 1 = n by omega] at k; rw [k] at l; exact absurd l (Nat.lt_irrefl 1)
theorem State.read (g : Ctx o x) (b : ∀ m i, IsBytes (x.bad m i)) (h : State o x n) (h2 : 2 ≤ n ∧ n ≤ 20) (c : x.Came o n)
    (q : 3 ≤ n → x.Calm o n (x.msg o n) (x.rs o n).th false) : Read o x n ∧ ∀ i, x.hon i → Speaks x.c.R n i → Heard o x n i := by
  have r : Read o x n := read_of g h2 (fun i s => if a : x.hon i then let ⟨_, _, k⟩ := h.long a s (c i s).1; (k.bytes g s).1
    else by rw [msg_bad (by omega) a]; exact b _ _) c
  exact ⟨r, fun i a s => let ⟨_, _, k⟩ := h.long a s (c i s).1; k.heard g h2.1 s r q a⟩
theorem walk (g : Ctx o x) (b : ∀ m i, IsBytes (x.bad m i)) (h21 : n ≤ 21) (p : ∀ m, 2 ≤ m → m < n → x.Came o m ∧ x.Test o m)
    (q : ∀ m, 3 ≤ m → m < n → x.Calm o m (x.msg o m) (x.rs o m).th false) : ∀ m, m + 2 ≤ n → State o x (m + 2)
  | 0, _ => fun _ a s => .inl ⟨by decide, first_step g (speaks_places s) a⟩
  | m + 1, l => fun i a s => by
    obtain ⟨c, e⟩ := p (m + 2) (by omega) l
    obtain ⟨r, k⟩ := (walk g b h21 p q m (by omega)).read g b ⟨by omega, by omega⟩ c (q _ · (by omega))
    have he := (g.hears (m + 2) i).2 s
    have d : (∃ j, Denied o x (m + 2) i j) → 3 ≤ m + 1 + 2 ∧ ∃ j, Denied o x (m + 1 + 2 - 1) i j := fun z => ⟨by omega, z⟩
    by_cases u : m + 2 ≤ 18
    · exact (run_step g ⟨by omega, u⟩ r e he a (k i a he.1)).imp (fun z => ⟨by omega, z⟩) fun z => .inr (d z)
    have ms := (g.speaks _ i).1 s
    rw [if_pos (by omega)] at ms
    rcases (show m = 17 ∨ m = 18 by omega) with rfl | rfl
    · exact (load_step g r e ms a (k i a he.1)).imp (fun z => ⟨by omega, z⟩) fun z => .inr (d z)
    · exact .inr ((last_step g r e ms a (k i a he.1)).imp (fun z => ⟨rfl, z⟩) d)
theorem tags_at (g : Ctx o x) (h : x.c.Tags n j i) : 3 ≤ n ∧ n ≤ 20 ∧ Speaks x.c.R n j := by
  rw [g.speaks]
  rcases h.2.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at a
  · exact ⟨by omega, by omega, by rw [if_neg (by omega)]; exact b⟩
  · exact ⟨by omega, by omega, by rw [if_pos (by omega)]; exact b⟩
/-- A place outside the holders does not answer close after its last message. -/
theorem gone (g : Ctx o x) (u : i ∈ x.c.R.places) (v : x.hon i) (s : ¬ Speaks x.c.R n i) (k : 18 < n → Sat o x 18 i (proc o x 18 i) (x.text o 18 i)) :
    x.told o n i = [] := by
  rw [g.speaks] at s
  have l : 18 < n := Classical.byContradiction fun z => s (by rw [if_neg z]; exact u)
  rw [if_pos l] at s
  have e : ∀ m, (x.run o (17 + m)).1 i = proc o x 18 i := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      have z : ¬ Hears x.c.R (17 + m + 1) i := by rw [g.hears, g.speaks, if_pos (by omega)]; exact s
      rw [← ih, ← Nat.add_assoc, Mixed.run]
      simp only [if_neg z, Spec.still]
  have c := (if_neg (by decide)).mp ((k l).close g (by decide) u v)
  rw [Mixed.told, show n - 1 = 17 + (n - 18) by omega, e]
  exact c
theorem test_18 (g : Ctx o x) : x.Test o 18 := by
  obtain ⟨-, k, p, -⟩ := g.par
  have l : (x.rs o 18).cs.length = 16 := by rw [(g.keeps (by decide)).2.2.1]; exact Hon.SF.ltab ..
  unfold Mixed.Test
  dsimp only
  rw [if_neg (by decide), if_neg (by decide)]
  refine ⟨?_, nofun⟩
  rw [Par.test, if_neg (by rw [k]; decide), if_pos p, Par.testP]
  simp only [l]
  exact ⟨nofun, nofun, nofun, nofun, nofun⟩
end Threshold.Moulin.Out.G
namespace Threshold.Moulin.Out
open G Spec Hon
/-- **A batch with false places.** -/
theorem goes_on : GoesOn := by
  intro o x n R a B d P ok kb hd nm sa b ks dr cm q h2 h21 p
  have g : Ctx o x := ⟨ok, kb, hd, nm, sa, ks, dr⟩
  have st : ∀ m, 2 ≤ m → m ≤ n → State o x m := fun m u v => by
    have := walk g b h21 p (fun m u v => q m u (Nat.le_of_lt v)) (m - 2) (by omega); rwa [show m - 2 + 2 = m by omega] at this
  have sn := st n h2 (Nat.le_refl _)
  have qn := fun z => q n z (Nat.le_refl _)
  have rd := fun m u (v : m < n) => (st m u (by omega)).read g b ⟨u, by omega⟩ (p m u v).1 (q m · (by omega))
  have ec : ∀ i j (z : Prop), x.c.Tags (n - 1) j i → (z → Denied o x (n - 1) i j) → x.Echo o (n - 1) z i j := fun i j z u v =>
    have w := tags_at g u; have r := rd (n - 1) (by omega) (by omega); echo_fair g r.1 u (r.2 j · w.2.2) v
  have pl : ∀ i, Speaks R 2 i ↔ i ∈ R.places := fun i => g.speaks 2 i
  have n1 : n - 1 + 1 = n := by omega
  have cl : ∀ i ∈ R.places, x.hon i → d i = [] ∨ Shut o x 2 i d B.rid true ∧ IsBytes (d i) := fun i u v => by
    by_cases s : Speaks R n i
    · rcases sn i v s with ⟨-, t, k⟩ | ⟨-, -, k, -⟩ | ⟨z, j, -, -, k, -⟩
      · have := k.close g h2 u v
        dsimp only at this
        split at this
        · exact .inr ⟨this.1, this.2.1⟩
        · exact .inl this
      · exact .inl k
      · rw [n1] at k; exact .inl k
    · exact .inl (gone g u v s fun l => ((rd 18 (by decide) l).2 i v ((g.speaks 18 i).2 u)).1)
  have mute : ∀ i, d i = [] → (L.tell o x.c B True i (d i) (x.tags 2 d i) (x.binds o i)).1 = false := fun i e => by
    unfold L.tell
    rw [if_pos fun u => u.2.2.2 e]
  refine ⟨fun i v s => ⟨first_len g (speaks_places s) v, ?_⟩, fun i j u => ec i j _ u nofun, fun h3 => sealed_fair g (fun i v s l => ?_) (qn h3),
    sealed_fair g (fun i v s l => ?_) cm, fun i u j w l => run_fair g (fun i u => ?_) u w l, fun c => ?_,
    booked g ⟨h2, h21⟩ fun m u v => ⟨(rd m u v).1, (p m u v).2⟩⟩
  · rcases sn i v s with ⟨l, t, k⟩ | ⟨rfl, k, w, z⟩ | ⟨z, j, k⟩
    · refine ⟨k.formed g ⟨h2, l⟩ s v qn, (k.told g h2 (speaks_places s) v cm).1, .inr ((if_neg (by omega)).mpr ⟨(k.bytes g s).2, fun l => ?_⟩)⟩
      exact List.ne_nil_of_length_pos (Nat.zero_lt_of_lt ((if_pos l).mp (k.close g h2 (speaks_places s) v)).2.2)
    · exact ⟨fun u => u.2.1 k, mute i w, .inr ((if_pos rfl).mpr ⟨k, z⟩)⟩
    · have e := k.1
      have w := k.2.2.1
      rw [n1] at e w
      refine ⟨fun ⟨_, _, u⟩ => ?_, mute i w, .inl ⟨j, e, ec i j _ k.2.1 fun _ => k⟩⟩
      rw [show a i = _ from e, if_neg nofun, if_pos (by rfl)] at u
      exact u ⟨j, k.2.1, rfl⟩
  · have := (g.len s).2.1
    obtain ⟨-, t, k⟩ := sn.long v s (show 1 < (a i).length by omega)
    exact k.shut h3
  · exact ((cl i ((pl i).1 s) v).resolve_left fun z => by rw [z] at l; cases l).1
  · by_cases v : x.hon i
    · obtain ⟨t, k⟩ := first_step g u v
      exact ⟨(k.bytes g ((pl i).2 u)).1, fun _ => ⟨_, t, k⟩⟩
    · exact ⟨by rw [msg_bad (by decide) v]; exact b _ _, fun z => absurd z v⟩
  · have l20 : n ≤ 20 := Classical.byContradiction fun z => by
      obtain rfl : n = 21 := by omega
      obtain ⟨i, u⟩ : ∃ i, i ∈ R.S := List.exists_mem_of_length_pos (by have := ok.S_len; omega)
      obtain ⟨l, f, -⟩ := c i ((g.speaks 21 i).2 u)
      refine f ⟨List.mem_append_left _ u, List.ne_nil_of_length_pos (by omega), ?_⟩
      rw [if_neg nofun, if_neg (by omega), if_neg (show ¬ (x.ledger o 21).round = 1 from nofun), if_pos (.inl rfl)]
      trivial
    have r := sn.read g b ⟨h2, l20⟩ c qn
    by_cases z : n = 19
    · subst z; exact offlist g r.1
    unfold Mixed.Named
    extract_lets
    split
    · next z =>
      subst z
      exact fun i u => ⟨fun w v => w ((r.2 i v ((g.speaks 20 i).2 u)).1.last rfl), unloaded g (rd 19 (by decide) (by decide)).1 (p 19 (by decide) (by decide)).2 r.1 u⟩
    split
    · next z => subst z; exact test_18 g
    have ra := fun m (l : m + 2 ≤ n) => if z : m + 2 = n then z ▸ r else rd (m + 2) (by omega) (by omega)
    have sp : ∀ m, m ≤ n → ∀ i ∈ R.places, Speaks R m i := fun m l i u => (g.speaks m i).2 (by rw [if_neg (by omega)]; exact u)
    have db : ∀ i ∈ R.places, IsBytes (d i) := fun i w => by
      by_cases v : x.hon i
      · exact (cl i w v).elim (fun z => z ▸ ib_nil) (·.2)
      · rw [show d i = x.bad 0 i from if_neg v]; exact b _ _
    refine ⟨fun i u Y v t => ?_, fun Y t f => differs g (told_of g (if z : n = 2 then z ▸ c else (p 2 (by decide) (by omega)).1) db
      (fun i u => (t i u).1) fun i u => (t i u).2) f ⟨h2, by omega⟩ (fun m l => (ra m l).1) fun m u v => (p m u v).2⟩
    obtain ⟨_, y, -⟩ := gv_tell g u (db i u) t
    have k := (r.2 i v (sp n (Nat.le_refl _) i u)).1
    obtain ⟨y1, y2⟩ := (k.told g h2 u v cm).2 _ t
    rw [y] at y2 ⊢
    refine meets g u (by omega) (fun m l => (ra m l).1) (fun m u v => (p m u v).2) fun m l => ?_
    have k' := ((ra m l).2 i v (sp _ l i u)).1
    exact ⟨_, k', y1.trans ((k.more (by omega)).2.2.2.1.trans (k'.more (by omega)).2.2.2.1.symm), y2.trans (k.run.1.trans k'.run.1.symm)⟩
end Threshold.Moulin.Out
