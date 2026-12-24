import Freshet.Proof.Core.HopEEnd
/-! # Hop E assembled

Along the game that reads `H` at showing, the adversary's view of `H` keeps every answer it has given, unless the state
turns bad; so the invariant on salted digests, and any clash, last until the end. With the couplings of each step and the
end, the game wins at most as often as the reduction's game, plus the end's error and the chance of a bad end. -/
noncomputable section
namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The view keeps its answers. -/
def ViewKeeps (w : W) (T : Tb) (w' : W) (T' : Tb) : Prop := ∀ y vy, view w T y = some vy → view w' T' y = some vy

theorem viewKeeps_refl (w : W) (T : Tb) : ViewKeeps w T w T := fun _ _ h => h
theorem viewKeeps_trans {w1 w2 w3 : W} {T1 T2 T3 : Tb} (h1 : ViewKeeps w1 T1 w2 T2) (h2 : ViewKeeps w2 T2 w3 T3) :
    ViewKeeps w1 T1 w3 T3 := fun y vy h => h2 y vy (h1 y vy h)

/-- **The adversary's lookup keeps the view and adds its answer.** -/
theorem look_keeps (w : W) (x : Bytes) (T : Tb) : ∀ r ∈ (lawWith roH (look w x) T).support,
    ViewKeeps w T r.1.2 r.2 ∧ view r.1.2 r.2 x = some r.1.1 ∧ r.1.2.slots = w.slots ∧ r.1.2.table = w.table ∧
      r.1.2.t = w.t ∧ (∀ z, T z ≠ none → r.2 z = T z) ∧ (∀ z, w.own z ≠ none → r.1.2.own z = w.own z) := by
  intro r hr
  unfold look at hr
  rcases htab : w.table x with _ | v
  · rw [htab] at hr
    by_cases hh : w.Hides x
    · simp only [if_pos hh] at hr
      rcases hown : w.own x with _ | v
      · rw [hown] at hr
        rw [lawWith_sample_seq] at hr
        simp only [lawWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
        obtain ⟨v, -, rfl⟩ := hr
        refine ⟨fun y vy hy => ?_, by simp [view, htab, hides_own, hh], rfl, rfl, rfl, fun _ _ => rfl, fun z hz => ?_⟩
        · rw [view_own v hh htab y]
          by_cases ey : y = x
          · subst ey; simp [view, htab, hh, hown] at hy
          · rw [update_of_ne ey]; exact hy
        · have : z ≠ x := fun c => by subst c; exact hz hown
          simp [update_of_ne this]
      · rw [hown] at hr
        simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr
        subst hr
        exact ⟨viewKeeps_refl w T, by simp [view, htab, hh, hown], rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · simp only [if_neg hh] at hr
      rw [lawWith_map, lawWith_call, PMF.mem_support_map_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      obtain ⟨e1, e2⟩ := mem_roH hr0
      refine ⟨fun y vy hy => ?_, ?_, rfl, rfl, rfl, fun z hz => ?_, fun _ _ => rfl⟩
      · dsimp only; rw [e1, view_T r0.1 hh htab y]
        by_cases ey : y = x
        · subst ey
          simp only [view, htab, if_neg hh] at hy
          rw [update_self, e2 vy hy]
        · rw [update_of_ne ey]; exact hy
      · dsimp only; rw [e1]; simp [view, htab, hh]
      · dsimp only; rw [e1]
        by_cases ez : z = x
        · subst ez; obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hz; rw [ho, e2 o ho, update_self]
        · rw [update_of_ne ez]
  · rw [htab] at hr
    simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨viewKeeps_refl w T, by simp [view, htab], rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem ro_grows {α : Type} (q : P α) (T : Tb) : ∀ r ∈ (lawWith roH q T).support, ∀ z, T z ≠ none → r.2 z = T z := by
  intro r hr z hz
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hz
  rw [ro_keeps _ q ho r hr, ho]

theorem viewKeeps_of {w w' : W} {T T' : Tb} (htab : w'.table = w.table) (hown : w'.own = w.own)
    (hH : ∀ y, w'.Hides y ↔ w.Hides y) (hT : ∀ z, T z ≠ none → T' z = T z) : ViewKeeps w T w' T' := by
  intro y vy hy
  unfold view at hy ⊢
  rw [htab, hown]
  rcases htb : w.table y with _ | v
  · rw [htb] at hy; simp only at hy ⊢
    by_cases hh : w.Hides y
    · rw [if_pos hh] at hy; rw [if_pos ((hH y).2 hh)]; exact hy
    · rw [if_neg hh] at hy; rw [if_neg (fun c => hh ((hH y).1 c)), hT y (by rw [hy]; simp)]; exact hy
  · rw [htb] at hy; simpa using hy

theorem leaves_and {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)

theorem look_t (w : W) (x : Bytes) : Leaves (fun r : Out × W => r.2.t = w.t) (look w x) := by
  unfold look
  split
  · rfl
  · split
    · split
      · rfl
      · exact fun v => rfl
    · exact leaves_map _ fun _ => rfl

theorem bindPre_t (a : Rho × Mat) (t : Vec 6 Fq) (msg : Bytes) (w : W) :
    Leaves (fun c : (Salt × Out) × W => c.2.t = w.t) (bindPre a t msg w) := by
  unfold bindPre
  refine leaves_seq' _ fun salt => leaves_seq (look_t w _) fun r1 h1 => ?_
  obtain ⟨h0, st1⟩ := r1
  exact leaves_seq (look_t st1 _) fun r2 h2 => h2.trans h1

theorem look_shape (w : W) (x : Bytes) : Leaves (fun r : Out × W => r.2.table = w.table ∧ r.2.slots = w.slots ∧
    ∀ z, w.own z ≠ none → r.2.own z = w.own z) (look w x) := by
  unfold look
  split
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · split
    · split
      · exact ⟨rfl, rfl, fun _ _ => rfl⟩
      · rename_i hown
        exact fun v => ⟨rfl, rfl, fun z hz => by
          have : z ≠ x := fun c => by subst c; exact hz hown
          simp [update_of_ne this]⟩
    · exact leaves_map _ fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩

theorem bindPre_shape (a : Rho × Mat) (t : Vec 6 Fq) (msg : Bytes) (w : W) :
    Leaves (fun c : (Salt × Out) × W => c.2.table = w.table ∧ c.2.slots = w.slots ∧
      ∀ z, w.own z ≠ none → c.2.own z = w.own z) (bindPre a t msg w) := by
  unfold bindPre
  refine leaves_seq' _ fun salt => leaves_seq (look_shape w _) fun r1 h1 => ?_
  obtain ⟨h0, st1⟩ := r1
  refine leaves_seq (look_shape st1 _) fun r2 h2 => ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun z hz =>
    (h2.2.2 z (by rw [h1.2.2 z hz]; exact hz)).trans (h1.2.2 z hz)⟩

/-- The shape of a binding's end in the game that reads `H` at showing. -/
theorem hostB_bind_shape (a : Rho × Mat) (o₀ : S.Off) (k : ℕ) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (w : W) :
    Leaves (fun q : (Move.bind (X := S.X) (Off := S.Off) k msg w1).Reply × W => q.2 = w ∨
      ∃ pt v e e', w.slots k = some e ∧ e.bound = none ∧ q.2.table = update w.table pt (some v) ∧
        (∀ z, w.own z ≠ none → q.2.own z = w.own z) ∧ q.2.slots = update w.slots k (some e') ∧
        e'.inp = e.inp ∧ e'.pt = e.pt ∧ e'.bound.isSome ∧ e'.salted = some pt ∧ e'.muD = e.muD ∧ q.2.t = w.t)
      (host S a o₀ true true false none (.bind k msg w1) w) := by
  simp only [host, common]
  rcases ht : w.t with _ | t
  · exact .inl rfl
  rcases hs : w.slots k with _ | e
  · exact .inl rfl
  dsimp only
  rcases hb : e.bound with _ | bb
  · refine leaves_seq (leaves_and (bindPre_shape a t msg w) (bindPre_t a t msg w)) fun c hct => leaves_seq' _ fun v => ?_
    have hc := hct.1
    dsimp only [bindPost]
    refine leaves_seq' _ fun u => .inr ⟨take 64 c.1.2 ++ w1Encode w1, v, e,
      { e with v := some v, u := u, bound := some (msg, c.1.1), salted := some (take 64 c.1.2 ++ w1Encode w1) },
      rfl, hb, by rw [hc.1], hc.2.2, by rw [hc.2.1], rfl, rfl, by simp, rfl, rfl, hct.2.trans ht⟩
  · exact .inl rfl

/-- The shape of a showing's end. -/
theorem hostB_show_shape (a : Rho × Mat) (o₀ : S.Off) (k : ℕ) (g : ZMod 512) (w : W) :
    Leaves (fun q : (Move.show (X := S.X) (Off := S.Off) k g).Reply × W => q.2 = w ∨
      ∃ e, w.slots k = none ∧ q.2.slots = update w.slots k (some e) ∧ q.2.table = w.table ∧ q.2.own = w.own ∧
        q.2.t = w.t ∧ e.bound = none)
      (host S a o₀ true true false none (.show k g) w) := by
  simp only [host, showing]
  rcases ht : w.t with _ | t
  · exact .inl rfl
  rcases hs : w.slots k with _ | e
  · dsimp only
    by_cases hk : k < S.cap
    · rw [if_pos hk]
      refine leaves_seq' _ fun c => leaves_seq' _ fun v => ?_
      dsimp only [showPost]
      split <;> exact leaves_seq' _ fun u => .inr ⟨_, rfl, rfl, rfl, rfl, ht, rfl⟩
    · rw [if_neg hk]; exact .inl rfl
  · exact .inl rfl
/-- **Each step of the game that reads `H` at showing keeps the adversary's view, or turns bad.** -/
theorem hostB_keeps (a : Rho × Mat) (o₀ : S.Off) (x : Move S.X S.Off) (w : W) (T : Tb) (hw : InvW S w) :
    ∀ r ∈ (lawWith roH (host S a o₀ true true false none x w) T).support,
      ViewKeeps w T r.1.2 r.2 ∨ BadB (S := S) r.1.2 r.2 := by
  intro r hr
  have hgrow := ro_grows _ T r hr
  have hleaf := lawWith_leaves (hostB_mono a o₀ x w) T r hr
  cases x with
  | hash y => exact .inl (look_keeps w y T r hr).1
  | key rr o =>
    refine .inl ?_
    have hl : Leaves (fun q : (Move.key (X := S.X) (Off := S.Off) rr o).Reply × W => q.2.table = w.table ∧
        q.2.own = w.own ∧ q.2.slots = w.slots)
        (host S a o₀ true true false none (.key rr o) w) := by
      show Leaves _ (pure _); cases w.t <;> exact ⟨rfl, rfl, rfl⟩
    obtain ⟨h1, h2, h3⟩ := lawWith_leaves hl T r hr
    exact viewKeeps_of h1 h2 (fun y => hides_of_slots h3 y) hgrow
  | answer k =>
    refine .inl ?_
    have hl : Leaves (fun q : (Move.answer (X := S.X) (Off := S.Off) k).Reply × W => q.2.table = w.table ∧
        q.2.own = w.own ∧ ∀ y, q.2.Hides y ↔ w.Hides y)
        (host S a o₀ true true false none (.answer k) w) := by
      show Leaves _ (pure _)
      rcases hs : w.slots k with _ | e
      · exact ⟨rfl, rfl, fun _ => Iff.rfl⟩
      · dsimp only; split
        · exact ⟨rfl, rfl, fun y => hides_update_same (we' := { e with answered := true }) hs rfl rfl y⟩
        · exact ⟨rfl, rfl, fun _ => Iff.rfl⟩
    obtain ⟨h1, h2, h3⟩ := lawWith_leaves hl T r hr
    exact viewKeeps_of h1 h2 h3 hgrow
  | «show» k g =>
    rcases lawWith_leaves (hostB_show_shape a o₀ k g w) T r hr with hq | ⟨e, hk, hsl, htab, hown, -, -⟩
    · exact .inl (hq ▸ viewKeeps_of rfl rfl (fun _ => Iff.rfl) hgrow)
    · by_cases hbad : BadB (S := S) r.1.2 r.2
      · exact .inr hbad
      refine .inl fun y vy hy => ?_
      have hH : ∀ z, r.1.2.Hides z ↔ w.Hides z ∨ z = e.inp ∨ z = e.pt := fun z =>
        (hides_of_slots (w' := r.1.2) (w := { w with slots := update w.slots k (some e) }) hsl z).trans
          (hides_newslot hk e z)
      unfold view at hy ⊢
      rw [htab, hown]
      rcases htb : w.table y with _ | v
      · rw [htb] at hy; simp only at hy ⊢
        by_cases hh : w.Hides y
        · rw [if_pos hh] at hy; rw [if_pos ((hH y).2 (.inl hh))]; exact hy
        · rw [if_neg hh] at hy
          by_cases hn : y = e.inp ∨ y = e.pt
          · exfalso; refine hbad (.inl ⟨k, e, by rw [hsl]; simp, ?_⟩)
            rcases hn with rfl | rfl
            · exact .inl (by rw [hgrow _ (by rw [hy]; simp), hy]; simp)
            · exact .inr (by rw [hgrow _ (by rw [hy]; simp), hy]; simp)
          · rw [if_neg (fun c => by rcases (hH y).1 c with c | c <;> [exact hh c; exact hn c]),
              hgrow y (by rw [hy]; simp)]; exact hy
      · rw [htb] at hy; simpa using hy
  | bind k msg w1 =>
    rcases lawWith_leaves (hostB_bind_shape a o₀ k msg w1 w) T r hr with hq |
      ⟨pt, v, e, e', hk, hbk, htab, hown, hsl, hi, hp, hb', hs', -, -⟩
    · exact .inl (hq ▸ viewKeeps_of rfl rfl (fun _ => Iff.rfl) hgrow)
    · by_cases hbad : BadB (S := S) r.1.2 r.2
      · exact .inr hbad
      refine .inl fun y vy hy => ?_
      have hH : ∀ z, r.1.2.Hides z ↔ w.Hides z := fun z =>
        (hides_of_slots (w' := r.1.2) (w := { w with slots := update w.slots k (some e') }) hsl z).trans
          (hides_update_same hk hi hp z)
      have hk' : r.1.2.slots k = some e' := by rw [hsl]; simp
      by_cases ey : y = pt
      · exfalso; subst ey
        refine hbad (.inr (.inr (.inr ⟨k, e', y, hk', hb', hs', ?_⟩)))
        unfold view at hy
        rcases htb : w.table y with _ | v0
        · rw [htb] at hy; simp only at hy
          by_cases hh : w.Hides y
          · rw [if_pos hh] at hy; exact .inr (.inl (by rw [hown y (by rw [hy]; simp), hy]; simp))
          · rw [if_neg hh] at hy; exact .inl (by rw [hgrow y (by rw [hy]; simp), hy]; simp)
        · obtain ⟨j, ej, msgj, saltj, hj, hbj, hsj⟩ := hw.1 y (by rw [htb]; simp)
          have hjk : j ≠ k := fun c => by subst c; rw [hk] at hj; cases hj; rw [hbk] at hbj; cases hbj
          exact .inr (.inr ⟨j, ej, hjk, by rw [hsl, update_of_ne hjk]; exact hj, by rw [hbj]; rfl, hsj⟩)
      · unfold view at hy ⊢
        rw [htab, update_of_ne ey]
        rcases htb : w.table y with _ | v0
        · rw [htb] at hy; simp only at hy ⊢
          by_cases hh : w.Hides y
          · rw [if_pos hh] at hy; rw [if_pos ((hH y).2 hh), hown y (by rw [hy]; simp)]; exact hy
          · rw [if_neg hh] at hy; rw [if_neg (fun c => hh ((hH y).1 c)), hgrow y (by rw [hy]; simp)]; exact hy
        · rw [htb] at hy; simpa using hy
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem invW_same {w w' : W} (hw : InvW S w) (ht : w'.table = w.table) (hs : w'.slots = w.slots)
    (htt : w.t.isSome → w'.t.isSome) : InvW S w' := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨fun x hx => ?_, fun k e hk => h2 k e (hs ▸ hk), fun k hk => h3 k (hs ▸ hk), fun k hk => htt (h4 k (hs ▸ hk))⟩
  rw [ht] at hx; obtain ⟨k, e, msg, salt, hk, hb, hsl⟩ := h1 x hx; exact ⟨k, e, msg, salt, hs ▸ hk, hb, hsl⟩

/-- **The shape of the state lasts along the game that reads `H` at showing.** -/
theorem invW_step (a : Rho × Mat) (o₀ : S.Off) (x : Move S.X S.Off) (w : W) (hw : InvW S w) :
    Leaves (fun q => InvW S q.2) (host S a o₀ true true false none x w) := by
  cases x with
  | hash y =>
    refine leaves_weaken (leaves_and (look_shape w y) (look_t w y)) fun r h => ?_
    exact invW_same hw h.1.1 h.1.2.1 (by rw [h.2]; exact id)
  | key r o =>
    show Leaves _ (pure _)
    rcases ht : w.t with _ | t
    · exact invW_same hw rfl rfl (by simp)
    · exact invW_same hw rfl rfl (by simp [ht])
  | answer k =>
    show Leaves _ (pure _)
    rcases hs : w.slots k with _ | e
    · exact hw
    · dsimp only; split
      · obtain ⟨h1, h2, h3, h4⟩ := hw
        refine ⟨fun x hx => ?_, fun j ej hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
        · obtain ⟨j, ej, msg, salt, hj, hb, hsl⟩ := h1 x hx
          by_cases c : j = k
          · subst c; rw [hs] at hj; cases hj; exact ⟨j, { e with answered := true }, msg, salt, by simp, hb, hsl⟩
          · exact ⟨j, ej, msg, salt, by simp [update_of_ne c, hj], hb, hsl⟩
        · by_cases c : j = k
          · subst c; simp at hj; subst hj; exact h2 j e hs
          · simp only [update_of_ne c] at hj; exact h2 j ej hj
        · by_cases c : j = k
          · subst c; exact h3 j (by simp [hs])
          · simp only [update_of_ne c] at hj; exact h3 j hj
        · by_cases c : j = k
          · subst c; exact h4 j (by simp [hs])
          · simp only [update_of_ne c] at hj; exact h4 j hj
      · exact hw
  | «show» k g =>
    simp only [host, showing]
    rcases ht : w.t with _ | t
    · exact hw
    rcases hs : w.slots k with _ | e
    · dsimp only
      by_cases hk : k < S.cap
      · rw [if_pos hk]
        refine leaves_seq' _ fun c => leaves_seq' _ fun v => ?_
        dsimp only [showPost]
        obtain ⟨h1, h2, h3, h4⟩ := hw
        have goal : ∀ u, InvW S { w with slots := update w.slots k (some ⟨c.2.1, g, take 64 c.2.2.1 ++ ([1] ++ List.ofFn c.1),
            take 64 c.2.2.2 ++ w1Encode (S.point o₀ (S.form (image a.2 (rotP g c.2.1)))), take 64 c.2.2.2, c.2.2.2, v, u,
            none, none, false⟩) } := fun u => by
          refine ⟨fun x hx => ?_, fun j ej hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
          · obtain ⟨j, ej, msg, salt, hj, hb, hsl⟩ := h1 x hx
            have c' : j ≠ k := fun c => by subst c; rw [hs] at hj; cases hj
            exact ⟨j, ej, msg, salt, by simp [update_of_ne c', hj], hb, hsl⟩
          · by_cases c' : j = k
            · subst c'; simp at hj; subst hj
              exact ⟨⟨c.2.2.1, c.1, rfl⟩, _, rfl, length_w1Encode _, length_take64 _⟩
            · simp only [update_of_ne c'] at hj; exact h2 j ej hj
          · by_cases c' : j = k
            · subst c'; exact hk
            · simp only [update_of_ne c'] at hj; exact h3 j hj
          · simp [ht]
        split <;> exact leaves_seq' _ fun u => goal u
      · rw [if_neg hk]; exact hw
    · exact hw
  | bind k msg w1 =>
    simp only [host, common]
    rcases ht : w.t with _ | t
    · exact hw
    rcases hs : w.slots k with _ | e
    · exact hw
    dsimp only
    rcases hb : e.bound with _ | bb
    · refine leaves_seq (leaves_and (bindPre_shape a t msg w) (bindPre_t a t msg w)) fun c hct => leaves_seq' _ fun v => ?_
      have hc := hct.1
      dsimp only [bindPost]
      obtain ⟨h1, h2, h3, h4⟩ := hw
      refine leaves_seq' _ fun u => ⟨fun x hx => ?_, fun j ej hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · by_cases ex : x = take 64 c.1.2 ++ w1Encode w1
        · refine ⟨k, { e with v := some v, u := u, bound := some (msg, c.1.1), salted := some (take 64 c.1.2 ++ w1Encode w1) }, msg, c.1.1, by simp [hc.2.1], rfl, by rw [ex]⟩
        · simp only [update_of_ne ex, hc.1] at hx
          obtain ⟨j, ej, msgj, saltj, hj, hbj, hsl⟩ := h1 x hx
          have c' : j ≠ k := fun c => by subst c; rw [hs] at hj; cases hj; rw [hb] at hbj; cases hbj
          exact ⟨j, ej, msgj, saltj, by simp [update_of_ne c', hc.2.1, hj], hbj, hsl⟩
      · by_cases c' : j = k
        · subst c'; simp at hj; subst hj; exact h2 j e hs
        · simp only [update_of_ne c', hc.2.1] at hj; exact h2 j ej hj
      · by_cases c' : j = k
        · subst c'; exact h3 j (by simp [hs])
        · simp only [update_of_ne c', hc.2.1] at hj; exact h3 j hj
      · show c.2.t.isSome; rw [hct.2, ht]; rfl
    · exact hw
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The state at the end of a binding. -/
def bindEnd (w2 : W) (k : ℕ) (e : WSlot) (msg : Bytes) (salt : Salt) (pt : Bytes) (v : Out) (u : Option Out) : W :=
  ⟨w2.s, w2.t, w2.r, update w2.table pt (some v), w2.own,
    update w2.slots k (some ⟨e.y, e.g, e.inp, e.pt, e.muD, e.hD, some v, u, some (msg, salt), some pt, e.answered⟩)⟩

/-- **What a binding's run leaves**: the state after its two lookups, with the view at the key and at the digest input,
and the end, which writes the value at the salted point and binds the slot. -/
theorem bindB_run (a : Rho × Mat) (o₀ : S.Off) (k : ℕ) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (w : W) (T : Tb)
    {t : Vec 6 Fq} {e : WSlot} (ht : w.t = some t) (hs : w.slots k = some e) (hb : e.bound = none) :
    ∀ r ∈ (lawWith roH (host S a o₀ true true false none (.bind k msg w1) w) T).support,
      ∃ (salt : Salt) (h0 hX v : Out) (u : Option Out) (w2 : W) (T2 : Tb), view w2 T2 (PK.of a t).encode = some h0 ∧
        view w2 T2 (take 64 h0 ++ formatted salt msg) = some hX ∧ ViewKeeps w T w2 T2 ∧
        w2.table = w.table ∧ w2.slots = w.slots ∧ w2.t = w.t ∧ (∀ z, w.own z ≠ none → w2.own z = w.own z) ∧
        (∀ z, T2 z ≠ none → r.2 z = T2 z) ∧
        r.1.2 = bindEnd w2 k e msg salt (take 64 hX ++ w1Encode w1) v u := by
  intro r hr
  simp only [host, common, ht, hs, hb, Bool.and_false, Bool.not_false] at hr
  rw [lawWith_seq, PMF.mem_support_bind_iff] at hr
  obtain ⟨r0, hr0, hr1⟩ := hr
  unfold bindPre at hr0
  rw [lawWith_sample_seq, PMF.mem_support_bind_iff] at hr0
  obtain ⟨salt, -, hr0⟩ := hr0
  rw [lawWith_seq, PMF.mem_support_bind_iff] at hr0
  obtain ⟨r1, hr1', hr0⟩ := hr0
  rw [lawWith_seq, PMF.mem_support_bind_iff] at hr0
  obtain ⟨r2, hr2', hr0⟩ := hr0
  rw [lawWith_pure, PMF.mem_support_pure_iff] at hr0
  subst hr0
  obtain ⟨k1, v1, s1, tb1, t1, g1, o1⟩ := look_keeps w _ T r1 hr1'
  obtain ⟨k2, v2, s2, tb2, t2, g2, o2⟩ := look_keeps _ _ _ r2 hr2'
  -- the value and the end
  have hr1'' := hr1
  rw [lawWith_seq, PMF.mem_support_bind_iff] at hr1''
  obtain ⟨rv, hrv, hrest⟩ := hr1''
  simp only [bindPost, if_true, map_eq_bind_pure_comp, LawfulMonad.bind_assoc, Function.comp, pure_bind] at hrest
  rw [lawWith_seq, PMF.mem_support_bind_iff] at hrest
  obtain ⟨ru, hru, hend⟩ := hrest
  rw [lawWith_call] at hru
  obtain ⟨eu1, -⟩ := mem_roH hru
  rw [lawWith_pure, PMF.mem_support_pure_iff] at hend
  have hrv2 : rv.2 = r2.2 := by
    rcases hev : e.v with _ | v0
    · rw [hev] at hrv; simp only [fresh] at hrv
      rw [lawWith_sample, PMF.mem_support_map_iff] at hrv; obtain ⟨_, -, rfl⟩ := hrv; rfl
    · rw [hev] at hrv; rw [lawWith_pure, PMF.mem_support_pure_iff] at hrv; rw [hrv]
  refine ⟨salt, r1.1.1, r2.1.1, rv.1, some ru.1, r2.1.2, r2.2, k2 _ _ v1, v2, viewKeeps_trans k1 k2, tb2.trans tb1,
    s2.trans s1, t2.trans t1, fun z hz => (o2 z (by rw [o1 z hz]; exact hz)).trans (o1 z hz), fun z hz => ?_, ?_⟩
  · rw [hend]; dsimp only; rw [eu1, hrv2]
    by_cases ez : z = take 48 rv.1
    · subst ez; obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hz
      rw [hrv2] at hru
      obtain ⟨-, e2⟩ := mem_roH hru
      rw [update_self, ho, e2 o ho]
    · rw [update_of_ne ez]
  · rw [hend]; rfl
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- Slots with a binding keep it, and a fixed key stays. -/
def KeepB (w q : W) : Prop :=
  (∀ k e, w.slots k = some e → e.bound.isSome →
    ∃ e', q.slots k = some e' ∧ e'.bound = e.bound ∧ e'.salted = e.salted ∧ e'.muD = e.muD) ∧
  (∀ k e, w.slots k = some e → ∃ e', q.slots k = some e' ∧ e'.muD = e.muD) ∧
  (w.t.isSome → q.t = w.t)

theorem keepB_of {w q : W} (hs : q.slots = w.slots) (ht : w.t.isSome → q.t = w.t) : KeepB w q :=
  ⟨fun k e h _ => ⟨e, hs ▸ h, rfl, rfl, rfl⟩, fun k e h => ⟨e, hs ▸ h, rfl⟩, ht⟩

theorem hostB_keepB (a : Rho × Mat) (o₀ : S.Off) (x : Move S.X S.Off) (w : W) :
    Leaves (fun q => KeepB w q.2) (host S a o₀ true true false none x w) := by
  cases x with
  | hash y => exact leaves_weaken (leaves_and (look_shape w y) (look_t w y)) fun r h => keepB_of h.1.2.1 fun _ => h.2
  | key r o =>
    show Leaves _ (pure _)
    rcases ht : w.t with _ | t
    · exact keepB_of rfl fun h => by simp [ht] at h
    · exact keepB_of rfl fun _ => rfl
  | answer k =>
    show Leaves _ (pure _)
    rcases hs : w.slots k with _ | e
    · exact keepB_of rfl fun _ => rfl
    · dsimp only; split
      · refine ⟨fun j ej hj _ => ?_, fun j ej hj => ?_, fun _ => rfl⟩
        · by_cases c : j = k
          · subst c; rw [hs] at hj; cases hj; exact ⟨{ e with answered := true }, by simp, rfl, rfl, rfl⟩
          · exact ⟨ej, by simp [update_of_ne c, hj], rfl, rfl, rfl⟩
        · by_cases c : j = k
          · subst c; rw [hs] at hj; cases hj; exact ⟨{ e with answered := true }, by simp, rfl⟩
          · exact ⟨ej, by simp [update_of_ne c, hj], rfl⟩
      · exact keepB_of rfl fun _ => rfl
  | «show» k g =>
    refine leaves_weaken (hostB_show_shape a o₀ k g w) fun q h => ?_
    rcases h with h | ⟨e, hk, hsl, -, -, htt, -⟩
    · rw [h]; exact keepB_of rfl fun _ => rfl
    · refine ⟨fun j ej hj _ => ?_, fun j ej hj => ?_, fun _ => ?_⟩
      · have c : j ≠ k := fun c => by subst c; rw [hk] at hj; cases hj
        exact ⟨ej, by rw [hsl, update_of_ne c]; exact hj, rfl, rfl, rfl⟩
      · have c : j ≠ k := fun c => by subst c; rw [hk] at hj; cases hj
        exact ⟨ej, by rw [hsl, update_of_ne c]; exact hj, rfl⟩
      · exact htt
  | bind k msg w1 =>
    refine leaves_weaken (hostB_bind_shape a o₀ k msg w1 w) fun q h => ?_
    rcases h with h | ⟨pt, v, e, e', hk, hbk, -, -, hsl, -, -, hb', hs', hm', htt⟩
    · rw [h]; exact keepB_of rfl fun _ => rfl
    · refine ⟨fun j ej hj hbj => ?_, fun j ej hj => ?_, fun _ => htt⟩
      · have c : j ≠ k := fun c => by subst c; rw [hk] at hj; cases hj; rw [hbk] at hbj; cases hbj
        exact ⟨ej, by rw [hsl, update_of_ne c]; exact hj, rfl, rfl, rfl⟩
      · by_cases c : j = k
        · subst c; rw [hk] at hj; cases hj; exact ⟨e', by rw [hsl]; simp, hm'⟩
        · exact ⟨ej, by rw [hsl, update_of_ne c]; exact hj, rfl⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem pkOf_keep {a : Rho × Mat} {w q : W} (hk : KeepB w q) (ht : w.t.isSome) : pkOf a q = pkOf a w := by
  unfold pkOf; rw [hk.2.2 ht]

/-- **A clash lasts, or the state turns bad.** -/
theorem clashB_step (a : Rho × Mat) (o₀ : S.Off) (x : Move S.X S.Off) (w : W) (T : Tb) (hw : InvW S w)
    (hc : ClashB a w T) : ∀ r ∈ (lawWith roH (host S a o₀ true true false none x w) T).support,
      ClashB a r.1.2 r.2 ∨ BadB (S := S) r.1.2 r.2 := by
  intro r hr
  rcases hostB_keeps a o₀ x w T hw r hr with hk | hb
  swap; · exact .inr hb
  have kb := lawWith_leaves (hostB_keepB a o₀ x w) T r hr
  obtain ⟨x0, vx, hv, hcl⟩ := hc
  refine .inl ⟨x0, vx, hk x0 vx hv, ?_⟩
  rcases hcl with ⟨k, e, hk', hmu⟩ | ⟨k, e, msg, salt, p, h0, hk', hb, hs, hmu, hv0, hne⟩ | h3
  · obtain ⟨e', hk'', hm⟩ := kb.2.1 k e hk'
    exact .inl ⟨k, e', hk'', by rw [hm]; exact hmu⟩
  · obtain ⟨e', hk'', hb', hs', -⟩ := kb.1 k e hk' (by rw [hb]; rfl)
    have ht := hw.2.2.2 k (by simp [hk'])
    exact .inr (.inl ⟨k, e', msg, salt, p, h0, hk'', by rw [hb', hb], by rw [hs', hs], hmu,
      by rw [pkOf_keep kb ht]; exact hk _ _ hv0, hne⟩)
  · exact .inr (.inr h3)
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem view_congr {w w' : W} {T : Tb} {y : Bytes} (ht : w'.table y = w.table y) (ho : w'.own = w.own)
    (hh : w'.Hides y ↔ w.Hides y) : view w' T y = view w T y := by
  unfold view; rw [ht, ho]
  by_cases c : w.Hides y
  · rw [if_pos c, if_pos (hh.2 c)]
  · rw [if_neg c, if_neg (fun c' => c (hh.1 c'))]

/-- The invariant on salted digests moves along a step that keeps the view, for slots whose binding is old. -/
theorem invB_old {a : Rho × Mat} {w q : W} {T T' : Tb} (hi : InvB a w T) (hk : ViewKeeps w T q T')
    (hpk : ∀ k e, w.slots k = some e → e.bound.isSome → pkOf a q = pkOf a w) {k : ℕ} {e : WSlot} {msg : Bytes}
    {salt : Salt} {p : Bytes} (hw : w.slots k = some e) (hb : e.bound = some (msg, salt)) (hs : e.salted = some p) :
    ∃ h0 hX, view q T' (pkOf a q) = some h0 ∧ view q T' (take 64 h0 ++ formatted salt msg) = some hX ∧
      List.take 64 p = take 64 hX := by
  obtain ⟨h0, hX, hv0, hvX, hpx⟩ := hi k e msg salt p hw hb hs
  exact ⟨h0, hX, by rw [hpk k e hw (by rw [hb]; rfl)]; exact hk _ _ hv0, hk _ _ hvX, hpx⟩

/-- **The invariant on salted digests lasts, or the state turns bad or clashes.** -/
theorem invB_step (a : Rho × Mat) (o₀ : S.Off) (x : Move S.X S.Off) (w : W) (T : Tb) (hw : InvW S w)
    (hi : InvB a w T) : ∀ r ∈ (lawWith roH (host S a o₀ true true false none x w) T).support,
      InvB a r.1.2 r.2 ∨ BadB (S := S) r.1.2 r.2 ∨ ClashB a r.1.2 r.2 := by
  intro r hr
  by_cases hbr : BadB (S := S) r.1.2 r.2
  · exact .inr (.inl hbr)
  rcases hostB_keeps a o₀ x w T hw r hr with hk | hb
  swap; · exact absurd hb hbr
  have kb := lawWith_leaves (hostB_keepB a o₀ x w) T r hr
  have hpk : ∀ k e, w.slots k = some e → e.bound.isSome → pkOf a r.1.2 = pkOf a w := fun k e he _ =>
    pkOf_keep kb (hw.2.2.2 k (by simp [he]))
  refine .inl ?_
  -- every bound slot of the end was bound before with the same binding, except the slot a binding binds
  cases x with
  | hash y =>
    have hs := (lawWith_leaves (look_shape w y) T r hr).2.1
    intro k e' msg salt p hk' hb hs'
    exact invB_old hi hk hpk (hs ▸ hk') hb hs'
  | key rr o =>
    have hl : Leaves (fun q : (Move.key (X := S.X) (Off := S.Off) rr o).Reply × W => q.2.slots = w.slots)
        (host S a o₀ true true false none (.key rr o) w) := by
      show Leaves _ (pure _); cases w.t <;> rfl
    have hs := lawWith_leaves hl T r hr
    intro k e' msg salt p hk' hb hs'
    exact invB_old hi hk hpk (hs ▸ hk') hb hs'
  | answer k =>
    have hl : Leaves (fun q : (Move.answer (X := S.X) (Off := S.Off) k).Reply × W => ∀ j e', q.2.slots j = some e' →
        ∃ e, w.slots j = some e ∧ e.bound = e'.bound ∧ e.salted = e'.salted)
        (host S a o₀ true true false none (.answer k) w) := by
      show Leaves _ (pure _)
      rcases hs : w.slots k with _ | e
      · exact fun j e' h => ⟨e', h, rfl, rfl⟩
      · dsimp only; split
        · intro j e' h
          by_cases c : j = k
          · subst c; simp at h; subst h; exact ⟨e, hs, rfl, rfl⟩
          · simp only [update_of_ne c] at h; exact ⟨e', h, rfl, rfl⟩
        · exact fun j e' h => ⟨e', h, rfl, rfl⟩
    intro j e' msg salt p hj hb hs'
    obtain ⟨e, he, hbe, hse⟩ := lawWith_leaves hl T r hr j e' hj
    exact invB_old hi hk hpk he (hbe.trans hb) (hse.trans hs')
  | «show» k g =>
    intro j e' msg salt p hj hb hs'
    rcases lawWith_leaves (hostB_show_shape a o₀ k g w) T r hr with hq | ⟨e, hk0, hsl, -, -, -, heb⟩
    · rw [hq] at hj; exact invB_old hi hk hpk hj hb hs'
    · by_cases c : j = k
      · subst c; rw [hsl] at hj; simp at hj; subst hj; rw [heb] at hb; cases hb
      · rw [hsl, update_of_ne c] at hj; exact invB_old hi hk hpk hj hb hs'
  | bind k msg w1 =>
    intro j e' msg' salt' p hj hb hs'
    have refused : r.1.2 = w → ∃ h0 hX, view r.1.2 r.2 (pkOf a r.1.2) = some h0 ∧
        view r.1.2 r.2 (take 64 h0 ++ formatted salt' msg') = some hX ∧ List.take 64 p = take 64 hX := fun hq => by
      rw [hq] at hj; exact invB_old hi hk hpk hj hb hs'
    rcases ht : w.t with _ | t
    · apply refused
      simp only [host, common, ht] at hr
      rw [lawWith_pure, PMF.mem_support_pure_iff] at hr; rw [hr]
    rcases hsk : w.slots k with _ | e
    · apply refused
      simp only [host, common, ht, hsk] at hr
      rw [lawWith_pure, PMF.mem_support_pure_iff] at hr; rw [hr]
    rcases hbk : e.bound with _ | bb
    swap
    · apply refused
      simp only [host, common, ht, hsk, hbk] at hr
      rw [lawWith_pure, PMF.mem_support_pure_iff] at hr; rw [hr]
    obtain ⟨salt, h0, hX, v, u, w2, T2, hv0, hvX, kk, tb, sl, tt, ow, grow, hend⟩ :=
      bindB_run a o₀ k msg w1 w T ht hsk hbk r hr
    set pt := take 64 hX ++ w1Encode w1 with hpt
    have hw2k : w2.slots k = some e := by rw [sl]; exact hsk
    set eb : WSlot := ⟨e.y, e.g, e.inp, e.pt, e.muD, e.hD, some v, u, some (msg, salt), some pt, e.answered⟩ with heb
    have hH : ∀ y, (bindEnd w2 k e msg salt pt v u).Hides y ↔ w2.Hides y := fun y =>
      (hides_of_slots (w' := bindEnd w2 k e msg salt pt v u) (w := { w2 with slots := update w2.slots k (some eb) }) rfl
        y).trans (hides_update_same (we' := eb) hw2k rfl rfl y)
    have vE : ∀ y, y ≠ pt → view (bindEnd w2 k e msg salt pt v u) r.2 y = view w2 r.2 y := fun y hy =>
      view_congr (by simp [bindEnd, update_of_ne hy]) rfl (hH y)
    have vG : ViewKeeps w2 T2 w2 r.2 := viewKeeps_of rfl rfl (fun _ => Iff.rfl) grow
    have lpt : pt.length = 832 := length_pt _ _
    have pk_ne : (PK.of a t).encode ≠ pt := fun c => by have := congrArg List.length c; rw [PK.length_encode, lpt] at this; omega
    by_cases c : j = k
    · subst c
      rw [hend] at hj; simp only [bindEnd, update_self, Option.some.injEq] at hj; subst hj
      simp only [Option.some.injEq, Prod.mk.injEq] at hb hs'
      obtain ⟨rfl, rfl⟩ := hb; subst hs'
      have hpkr : pkOf a r.1.2 = (PK.of a t).encode := by rw [hend]; simp [pkOf, bindEnd, tt, ht]
      refine ⟨h0, hX, ?_, ?_, take64_prefix hX _⟩
      · rw [hpkr, hend, vE _ pk_ne]; exact vG _ _ hv0
      · by_cases cX : take 64 h0 ++ formatted salt msg = pt
        · exfalso; refine hbr ?_
          rw [hend]
          refine .inr (.inr (.inr ⟨j, eb, pt, by simp [bindEnd, eb], by simp [eb], rfl, ?_⟩))
          rw [cX] at hvX
          unfold view at hvX
          rcases htb : w2.table pt with _ | v0
          · rw [htb] at hvX; simp only at hvX
            by_cases hh : w2.Hides pt
            · rw [if_pos hh] at hvX; exact .inr (.inl (by simp [bindEnd, hvX]))
            · rw [if_neg hh] at hvX; exact .inl (by rw [grow _ (by rw [hvX]; simp), hvX]; simp)
          · obtain ⟨j0, ej0, m0, s0, hj0, hb0, hs0⟩ := hw.1 pt (by rw [← tb, htb]; simp)
            have hj0k : j0 ≠ j := fun c => by subst c; rw [hsk] at hj0; cases hj0; rw [hbk] at hb0; cases hb0
            exact .inr (.inr ⟨j0, ej0, hj0k, by simp [bindEnd, update_of_ne hj0k, sl, hj0], by rw [hb0]; rfl, hs0⟩)
        · rw [hend, vE _ cX]; exact vG _ _ hvX
    · rw [hend] at hj; simp only [bindEnd, update_of_ne c, sl] at hj
      exact invB_old hi hk hpk hj hb hs'
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem hostB_own (a : Rho × Mat) (o₀ : S.Off) (x : Move S.X S.Off) (w : W) :
    Leaves (fun q => ∀ z, w.own z ≠ none → q.2.own z ≠ none) (host S a o₀ true true false none x w) := by
  cases x with
  | hash y => exact leaves_weaken (look_shape w y) fun r h z hz => by rw [h.2.2 z hz]; exact hz
  | key r o => show Leaves _ (pure _); cases w.t <;> exact fun z hz => hz
  | answer k =>
    show Leaves _ (pure _)
    rcases w.slots k with _ | e
    · exact fun z hz => hz
    · dsimp only; split <;> exact fun z hz => hz
  | «show» k g =>
    refine leaves_weaken (hostB_show_shape a o₀ k g w) fun q h z hz => ?_
    rcases h with h | ⟨e, -, -, -, ho, -⟩
    · rw [h]; exact hz
    · rw [ho]; exact hz
  | bind k msg w1 =>
    refine leaves_weaken (hostB_bind_shape a o₀ k msg w1 w) fun q h z hz => ?_
    rcases h with h | ⟨pt, v, e, e', -, -, -, ho, -⟩
    · rw [h]; exact hz
    · rw [ho z hz]; exact hz

/-- **A bad state with the shape of the game's states stays so.** -/
theorem badBC_stays (a : Rho × Mat) (o₀ : S.Off) (x : Move S.X S.Off) (w : W) (T : Tb) (hw : InvW S w)
    (hb : BadB (S := S) w T ∨ ClashB a w T) : ∀ r ∈ (lawWith roH (host S a o₀ true true false none x w) T).support,
      (BadB (S := S) r.1.2 r.2 ∨ ClashB a r.1.2 r.2) ∧ InvW S r.1.2 := by
  intro r hr
  refine ⟨?_, lawWith_leaves (invW_step a o₀ x w hw) T r hr⟩
  rcases hb with hb | hc
  · have kb := lawWith_leaves (hostB_keepB a o₀ x w) T r hr
    exact .inl (badB_mono (lawWith_leaves (hostB_mono a o₀ x w) T r hr) (ro_grows _ T r hr)
      (fun k e he hbk => by
        obtain ⟨e', h1, h2, h3, -⟩ := kb.1 k e he hbk
        exact ⟨e', h1, by rw [h2]; exact hbk, h3⟩)
      (lawWith_leaves (hostB_own a o₀ x w) T r hr) hb)
  · rcases clashB_step a o₀ x w T hw hc r hr with h | h
    · exact .inr h
    · exact .inl h
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem mem_under {σ : Type} {k : (x : Move S.X S.Off) → σ → Prg (x.Reply × σ)} {x : Move S.X S.Off} {u : σ × Tb}
    {r : x.Reply × σ × Tb} (hr : r ∈ (under roH k x u).support) :
    ∃ r0 ∈ (lawWith roH (k x u.1) u.2).support, r = (r0.1.1, r0.1.2, r0.2) := by
  unfold under at hr; rw [PMF.mem_support_map_iff] at hr; obtain ⟨r0, h, rfl⟩ := hr; exact ⟨r0, h, rfl⟩

/-- **Hop E.** The game that reads `H` at showing wins at most as often as the reduction's game against `ShortLived`,
plus the end's error and the chance of a bad end. -/
theorem odds_B_le (o₀ : S.Off) (𝒜 : Adversary S) :
    oddsAt (game S o₀ true true false 𝒜) (fun _ => none) ≤
      oddsAt (ShortLived.game S (embed o₀ 𝒜)) (fun _ => none) + (4 * S.cap : ℝ≥0∞) / 2 ^ 512 + badB o₀ 𝒜 := by
  rw [odds_short_embed]
  unfold game badB
  rw [oddsAt_sample, ← mean_const (unif (Rho × Mat)) ((4 * S.cap : ℝ≥0∞) / 2 ^ 512), ← mean_add, ← mean_add]
  refine mean_mono _ fun a _ => ?_
  rw [oddsAt_sample, ← mean_const S.share ((4 * S.cap : ℝ≥0∞) / 2 ^ 512), ← mean_add, ← mean_add]
  refine mean_mono _ fun s _ => ?_
  rw [oddsAt_serve_eq]
  set ε : ℝ≥0∞ := (4 * S.cap : ℝ≥0∞) / 2 ^ 512 with hε
  have key := mean_lawWith_rel_until_bad_left' (h := under roH (host S a o₀ true true false none))
    (h' := under roH (comp a o₀))
    (fun u v => RelE u.1 u.2 v.1.1 v.1.2 v.2 ∧ InvB a u.1 u.2 ∧ InvW S u.1 ∧ ¬ ClashB a u.1 u.2)
    (fun u => (BadB (S := S) u.1 u.2 ∨ ClashB a u.1 u.2) ∧ InvW S u.1) ?step ?stays
    (F := fun r => oddsAt (fin a r.1 r.2.1) r.2.2)
    (F' := fun r => oddsAt (winsWith S call a (outOf (r.1, r.2.1.1)) r.2.1.2.t r.2.1.2.sessions) r.2.2 + ε)
    (fun r => by unfold oddsAt; exact mean_le_one _ fun _ => ind_le_one _)
    (fun out u v h => end_le a h.1 h.2.2.2 h.2.1 h.2.2.1 out) (𝒜 a)
    (s := (W.start s, fun _ => none)) (t := ((Sim.start, ⟨s, none, 0, fun _ => none⟩), fun _ => none)) (.inl ?start)
  · refine key.trans ?_
    rw [mean_add, mean_const]
    gcongr
    exact mean_mono _ fun r _ => ind_mono fun h => h.1
  case start =>
    refine ⟨⟨rfl, rfl, rfl, rfl, fun k => trivial, rfl, rfl, rfl, fun k => trivial, fun k e h => by simp [W.start] at h,
      fun x _ => rfl, fun x h => by obtain ⟨k, e, h, -⟩ := h; simp [W.start] at h, fun x h => by simp [W.start] at h,
      fun x h => by obtain ⟨k, e, h, -⟩ := h; simp [W.start] at h, fun x h => by simp [W.start] at h⟩,
      fun k e msg salt p h => by simp [W.start] at h, ⟨fun x h => by simp [W.start] at h, fun k e h => by simp [W.start] at h,
      fun k h => by simp [W.start] at h, fun k h => by simp [W.start] at h⟩, ?_⟩
    rintro ⟨x, vx, hv, -⟩
    simp [view, W.start, W.Hides] at hv
  case step =>
    intro x u v hrel hnb
    obtain ⟨w, T⟩ := u
    obtain ⟨⟨sim, sk⟩, T'⟩ := v
    obtain ⟨hR, hI, hW, hC⟩ := hrel
    have c : RC (GoalE x) (host S a o₀ true true false none x w) (comp a o₀ x (sim, sk)) T T' := by
      cases x with
      | hash y => exact rcE_hash a o₀ hR y
      | key r o => exact rcE_key a o₀ hR r o
      | «show» k g => exact rcE_show a o₀ hR k g
      | bind k msg w1 => exact rcE_bind a o₀ hR k msg w1
      | answer k => exact rcE_answer a o₀ hR k
    have c' : Coupled (fun r r' => (r.1 = r'.1 ∧ RelE r.2.1 r.2.2 r'.2.1.1 r'.2.1.2 r'.2.2) ∨ BadB (S := S) r.2.1 r.2.2) 1 0
        (under roH (host S a o₀ true true false none) x (w, T)) (under roH (comp a o₀) x ((sim, sk), T')) := by
      unfold under
      exact Coupled.map (c.mono (fun r r' h => h) le_rfl le_rfl)
    have c'' := Coupled.and_left c' (P := fun r => InvW S r.2.1 ∧ (InvB a r.2.1 r.2.2 ∨ BadB (S := S) r.2.1 r.2.2 ∨
        ClashB a r.2.1 r.2.2)) fun r hr => by
      obtain ⟨r0, hr0, rfl⟩ := mem_under hr
      exact ⟨lawWith_leaves (invW_step a o₀ x w hW) T r0 hr0, invB_step a o₀ x w T hW hI r0 hr0⟩
    refine Coupled.mono c'' (fun r r' h => ?_) le_rfl le_rfl
    obtain ⟨h1, hw', hi'⟩ := h
    by_cases hb : BadB (S := S) r.2.1 r.2.2
    · exact .inr ⟨.inl hb, hw'⟩
    by_cases hc : ClashB a r.2.1 r.2.2
    · exact .inr ⟨.inr hc, hw'⟩
    rcases h1 with ⟨e, hR'⟩ | hb'
    · exact .inl ⟨e, hR', hi'.resolve_right (by rintro (h | h) <;> [exact hb h; exact hc h]), hw', hc⟩
    · exact absurd hb' hb
  case stays =>
    intro x u hbad r hr
    obtain ⟨r0, hr0, rfl⟩ := mem_under hr
    obtain ⟨h, hw⟩ := badBC_stays a o₀ x u.1 u.2 hbad.2 hbad.1 r0 hr0
    exact ⟨h, hw⟩
end Freshet.Core.Games
