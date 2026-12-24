import MoulinCores.Proof.Close.Post

/-! # The early host and the lazy host show the same -/
noncomputable section
namespace MoulinCores.Close
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {N : Counts} {ball : Seed → Out} {k : Public} {u : Lazy p}

/-- The step of `lawWith_late` at one call. -/
abbrev EarlyCell (N : Counts) (ball : Seed → Out) (k : Public) (u : Lazy p) (x : Ask p) : Prop :=
  ∃ a f, OneCell (lazy N ball k) (simWith N k (early ball k)) (·.seen) (post ball k) x u a f

theorem EarlyCell.of {x : Ask p} (a : Name) (f : Ahead → PMF ((x.Reply × Writes) × Seen p × Ahead))
    (reads : ∀ m, simWith N k (early ball k) x (u.seen, m) = (f (m a)).map fun r => (r.1, r.2.1, update m a r.2.2))
    (agrees : (post ball k u a).bind f = (lazy N ball k x u).bind fun r => (post ball k r.2 a).map fun h => (r.1, r.2.seen, h))
    (others : ∀ r ∈ (lazy N ball k x u).support, ∀ b, b ≠ a → post ball k r.2 b = post ball k u b) : EarlyCell N ball k u x :=
  oneCell (L := lazy N ball k) (E := simWith N k (early ball k)) (pr := (·.seen)) (post := post ball k) a f reads agrees others
theorem early_refused {x : Ask p} (hx : ¬ u.seen.Allows N x) : EarlyCell N ball k u x :=
  ⟨0, _, .idle 0 (fun m => by simp only [simWith, lazy, hx, if_false, PMF.pure_map]) fun r hr b => by
    simp only [lazy, hx, if_false, PMF.mem_support_pure_iff] at hr; rw [hr]⟩
theorem early_key : EarlyCell N ball k u .key := by
  have hx : u.seen.Allows N .key := trivial
  exact ⟨0, _, .idle 0 (fun m => by simp only [simWith, lazy, hx, if_true, Seen.reply, PMF.pure_map, pure, Seen.note]) fun r hr b => by
    simp only [lazy, hx, if_true, PMF.mem_support_pure_iff] at hr; rw [hr]; rfl⟩
/-- A call whose reply reads no arc and no response. -/
theorem early_idle (h : Sound N u) {x : Ask p} (hx : u.seen.Allows N x) (e : lazy N ball k x u = u.plain k x)
    (e' : ∀ m, simWith N k (early ball k) x (u.seen, m) =
      (u.seen.reply k u.arc (asked k u.seen) x).map fun r => ((r, []), u.seen.note x r, m))
    (hb : ∀ b, Spares b x) : EarlyCell N ball k u x :=
  ⟨0, _, .idle 0 (fun m => by rw [e, e', Lazy.plain, PMF.map_comp]; rfl) fun r hr b => by
    rw [e] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact post_plain h hx y b (hb b)⟩
theorem early_others (h : Sound N u) {x : Ask p} (hx : u.seen.Allows N x) (e : lazy N ball k x u = u.plain k x) {a : Name}
    (hb : ∀ b ≠ a, Spares b x) :
    ∀ r ∈ (lazy N ball k x u).support, ∀ b, b ≠ a → post ball k r.2 b = post ball k u b := fun r hr b hb' => by
  rw [e] at hr
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact post_plain h hx y b (hb b hb')

theorem early_round (h : Sound N u) {a J υ v} (hx : u.seen.Allows N (.round a J υ v)) : EarlyCell N ball k u (.round a J υ v) := by
  have e : lazy N ball k (.round a J υ v) u = u.plain k _ := if_pos hx
  refine .of a (fun _ => (early ball k (u.seen.plan a) (u.seen.moves a) (u.seen.error a - p.moved J) υ).map fun c =>
    (((), []), u.seen.note (.round a J υ v) (), c)) (fun m => ?_) ?_ (early_others h hx e fun _ hb => hb)
  · simp only [simWith, hx, if_true, PMF.map_comp, comp_def]
  · obtain ⟨h1, h2, h3⟩ := h.counted.fresh a hx.2.2.1
    have h4 : u.z a = none := by_contra fun t => (h.shown a t).1 hx.2.2.1
    rw [PMF.bind_const, e, Lazy.plain, PMF.bind_map, Seen.reply]
    simp only [pure, PMF.pure_bind, comp_def]
    refine congrArg _ ?_
    rw [post_rounded (by simp [Seen.note])]
    let u' : Lazy p := { u with seen := u.seen.note (.round a J υ v) () }
    have e1 (w) : u'.fill a w = w := funext fun i => if_neg (by simp [u', Seen.note, h1, h2])
    have e2 (c ψ) : merge (u'.Read a c) (u'.seen.lows a) ψ = ψ := funext fun i => if_neg (h3 _ _)
    have e3 : u'.answer a = unif Out := if_neg h2
    show _ = (unif High).bind fun w => (u'.answer a).bind fun o => u'.rest ball k a (u'.fill a w) o
    simp only [e1, e3, Lazy.rest, e2, Lazy.response, early]
    simp only [u', h4, Option.elim, Seen.note, update_self, Option.getD_some, Seen.plan]

theorem early_top (h : Sound N u) {a slots} (hx : u.seen.Allows N (.top a slots)) : EarlyCell N ball k u (.top a slots) := by
  refine .of a (fun c => .pure ((onSlots slots c.arc, []), u.seen.note (.top a slots) (onSlots slots c.arc), c)) (fun m => ?_) ?_ ?_
  · simp only [simWith, hx, if_true, Seen.reply, pure, PMF.pure_map, update_eq_self]
  · let u' (w : High) : Lazy p :=
      { u with seen := u.seen.note (.top a slots) (onSlots slots (u.fill a w)), arc := update u.arc a (u.fill a w) }
    have e1 (w w') : (u' w).fill a w' = u.fill a (merge (p.slot · ∈ slots) w w') := funext fun i => by
      by_cases h1 : a ∈ u.seen.settled <;> by_cases h2 : p.slot i ∈ u.seen.tops a <;> by_cases h3 : p.slot i ∈ slots <;>
        simp [u', Lazy.fill, Seen.note, merge, h1, h2, h3]
    have e2 (w w') : onSlots slots (u.fill a w) = onSlots slots (u.fill a (merge (p.slot · ∈ slots) w w')) := funext fun i => by
      by_cases h3 : p.slot i ∈ slots <;> simp [onSlots, Lazy.fill, merge, h3]
    let F (w : High) := (u.answer a).bind fun o => (u.rest ball k a (u.fill a w) o).bind fun c =>
      PMF.pure (((onSlots slots (u.fill a w), []), u.seen.note (.top a slots) (onSlots slots (u.fill a w)), c) :
        ((Ask.top a slots).Reply × Writes) × Seen p × Ahead)
    refine (?_ : _ = (unif High).bind F).trans ((unif_merged (p.slot · ∈ slots) F).symm.trans ?_)
    · rw [post_rounded hx.1]
      simp only [PMF.bind_bind, F]
      exact congrArg _ (funext fun w => congrArg _ (funext fun o => rest_bind a _ o fun w _ _ c =>
        .pure ((onSlots slots w, []), u.seen.note (.top a slots) (onSlots slots w), c)))
    · simp only [lazy, hx, if_true, PMF.bind_map, comp_def]
      refine congrArg _ (funext fun w => ?_)
      rw [post_rounded (u := u' w) hx.1, PMF.map_bind]
      refine congrArg _ (funext fun w' => ?_)
      rw [e1, PMF.map_bind]
      simp only [F, ← e2]
      rfl
  · intro r hr b hb
    simp only [lazy, hx, if_true] at hr
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (post_other (u := { u with seen := u.seen.note (.top a slots) (0 : High) }) hb _ 0 none 0).1.trans (post_plain h hx (0 : High) b hb)

theorem early_settle (h : Sound N u) {a msg} (hx : u.seen.Allows N (.settle a msg)) : EarlyCell N ball k u (.settle a msg) := by
  refine .of a (fun c => .pure ((c.arc, [(msg, [(c.arc, c.value)])]), u.seen.note (.settle a msg) c.arc, c)) (fun m => ?_) ?_ ?_
  · simp only [simWith, hx, if_true, PMF.pure_map, update_eq_self]
  · rw [post_rounded hx.1.1]
    simp only [lazy, hx, if_true, PMF.bind_bind, PMF.bind_map, comp_def, Lazy.answer, hx.2.1, if_false]
    refine congrArg _ (funext fun w => congrArg _ (funext fun o => ?_))
    let u' : Lazy p := { u with
      seen := u.seen.note (.settle a msg) (u.fill a w), arc := update u.arc a (u.fill a w), value := update u.value a o
      count := u.count + 1 }
    have hs : a ∈ u'.seen.settled := .inl rfl
    have e : post ball k u' a = u.rest ball k a (u.fill a w) o := by
      rw [post_rounded (u := u') hx.1.1]
      simp only [Lazy.fill_settled hs, Lazy.answer, hs, if_true, PMF.pure_bind, PMF.bind_const]
      simp only [u', update_self]
      rfl
    rw [rest_bind a _ o fun w o _ c => PMF.pure ((w, [(msg, [(w, o)])]), u.seen.note (.settle a msg) w, c)]
    exact (congrArg (PMF.map _) e).symm
  · intro r hr b hb
    simp only [lazy, hx, if_true] at hr
    obtain ⟨w, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (post_other (u := { u with seen := u.seen.note (.settle a msg) (0 : High) }) hb _ o none _).2.1.trans
      (post_plain h hx (0 : High) b hb)

theorem early_low (h : Sound N u) {a slots c} (hx : u.seen.Allows N (.low a slots c)) : EarlyCell N ball k u (.low a slots c) := by
  have e : lazy N ball k (.low a slots c) u = u.plain k _ := if_pos hx
  refine .of a (fun d => (if c = d.chal then .pure (onSlots slots d.low) else (unif (Vec 6 Fq)).map (onSlots slots)).map fun r =>
    ((r, []), u.seen.note (.low a slots c) r, d)) (fun m => ?_) ?_ (early_others h hx e fun _ hb => hb)
  · simp only [simWith, hx, if_true, PMF.map_comp, comp_def, update_eq_self]; rfl
  let u' (ψ : Vec 6 Fq) : Lazy p := { u with seen := u.seen.note (.low a slots c) (onSlots slots ψ) }
  let G (ψ : Vec 6 Fq) (d : Ahead) : ((Ask.low a slots c).Reply × Writes) × Seen p × Ahead :=
    ((onSlots slots ψ, []), u.seen.note (.low a slots c) (onSlots slots ψ), d)
  have off {i : Place} (hi : p.slot i ∉ slots) (ψ c') : ((u' ψ).Read a c' i ↔ u.Read a c' i) ∧ (u' ψ).seen.lows a i = u.seen.lows a i := by
    simp [u', Lazy.Read, Seen.note, Seen.plan, hi]
  have hit {i : Place} (hi : p.slot i ∈ slots) (ψ c') : ((u' ψ).Read a c' i ↔ c = c') ∧ (u' ψ).seen.lows a i = ψ i ∧ ¬ u.Read a c' i := by
    refine ⟨?_, ?_, ?_⟩
    · simp [u', Lazy.Read, Seen.note, Seen.plan, hi]
    · simp [u', Seen.note, onSlots, hi]
    · simp [Lazy.Read, hx.2.2 _ hi]
  have key (w o) : ((u.rest ball k a w o).bind fun d => (if c = d.chal then .pure (onSlots slots d.low)
      else (unif (Vec 6 Fq)).map (onSlots slots)).map fun r => ((r, []), u.seen.note (.low a slots c) r, d)) =
      (unif (Vec 6 Fq)).bind fun ψ => ((u' ψ).rest ball k a w o).map (G ψ) := by
    simp only [Lazy.rest, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]
    by_cases hc : c = chalOf ball o
    · have e1 (ψ ψ') : merge ((u' ψ).Read a c) ((u' ψ).seen.lows a) ψ' =
          merge (u.Read a c) (u.seen.lows a) (merge (p.slot · ∈ slots) ψ ψ') := funext fun i => by
        by_cases hi : p.slot i ∈ slots
        · simp [merge, hit hi ψ c, hi]
        · simp [merge, off hi ψ c, hi]
      have e2 (ψ ψ') : onSlots slots ψ = onSlots slots (merge (u.Read a c) (u.seen.lows a) (merge (p.slot · ∈ slots) ψ ψ')) :=
        funext fun i => by
          by_cases hi : p.slot i ∈ slots
          · simp [onSlots, merge, (hit hi 0 c).2.2, hi]
          · simp [onSlots, hi]
      simp only [← hc, if_true, PMF.pure_map]
      rw [← unif_merged (p.slot · ∈ slots)]
      refine congrArg _ (funext fun ψ => congrArg _ (funext fun ψ' => ?_))
      simp only [e1, G, ← e2]
      rfl
    · have e1 (ψ ψ') : merge ((u' ψ).Read a (chalOf ball o)) ((u' ψ).seen.lows a) ψ' =
          merge (u.Read a (chalOf ball o)) (u.seen.lows a) ψ' := funext fun i => by
        by_cases hi : p.slot i ∈ slots
        · simp [merge, hit hi ψ (chalOf ball o), hc]
        · simp [merge, off hi ψ (chalOf ball o)]
      simp only [hc, if_false, e1, PMF.map_comp, comp_def]
      rw [PMF.bind_comm _ (unif (Vec 6 Fq))]
      exact congrArg _ (funext fun ψ' => PMF.bind_comm _ _ _)
  rw [post_rounded hx.1.1, e, Lazy.plain]
  simp only [PMF.bind_bind, key]
  refine ext_mean fun g => ?_
  have e3 (ψ) : post ball k (u' ψ) a = (unif High).bind fun w => (u.answer a).bind fun o => (u' ψ).rest ball k a (u.fill a w) o :=
    post_rounded (u := u' ψ) hx.1.1
  simp only [Seen.reply, mean_bind, mean_map, mean_map']
  simp only [u'] at e3
  simp only [e3, mean_bind]
  rw [mean_comm (unif (Vec 6 Fq))]
  exact congrArg _ (funext fun w => mean_comm ..)

/-- A call whose reply reads the arc of a settled attempt. -/
theorem early_arc (h : Sound N u) {x : Ask p} (hx : u.seen.Allows N x) {a : Name} (ha : a ∈ u.seen.settled)
    (e : lazy N ball k x u = u.plain k x) (y : High → x.Reply) (e' : u.seen.reply k u.arc (asked k u.seen) x = .pure (y (u.arc a)))
    (e'' : ∀ m, simWith N k (early ball k) x (u.seen, m) = .pure ((y (m a).arc, []), u.seen.note x (y (m a).arc), m))
    (hb : ∀ b, Spares b x) : EarlyCell N ball k u x := by
  refine .of a (fun d => .pure ((y d.arc, []), u.seen.note x (y d.arc), d)) (fun m => ?_) ?_ (early_others h hx e fun b _ => hb b)
  · rw [e'', PMF.pure_map, update_eq_self]
  · rw [e, Lazy.plain, e', PMF.pure_map, PMF.pure_bind, post_plain h hx _ a (hb a), post_settled h ha]
    exact rest_bind a _ _ fun w _ _ d => .pure ((y w, []), u.seen.note x (y w), d)

theorem early_verdict (h : Sound N u) {a v} (hx : u.seen.Allows N (.verdict a v)) : EarlyCell N ball k u (.verdict a v) := by
  obtain ⟨⟨hs, -, hr⟩, h1, h2⟩ := h.agreed a v hx.1
  have hc : u.chal ball a = some (chalOf ball (u.value a)) := if_pos hs
  let out (z : Vec 5 Fq) (b : Bool) : Option (Vec 5 Fq) := if b then some z else none
  let f (c : Chal) (d : Ahead) : PMF ((Option (Vec 5 Fq) × Writes) × Seen p × Ahead) := if v.chal = c then
    (u.seen.toss a v).map fun b => ((out d.z b, []), u.seen.note (.verdict a v) (out d.z b), d) else .pure ((none, []), u.seen, d)
  refine .of a (fun d => f d.chal d) (fun m => ?_) ?_ fun r hr b hb => ?_
  · simp only [simWith, hx, if_true, f]
    split_ifs
    · refine ext_mean fun g => ?_
      simp only [Seen.reply, mean_map, mean_bind']
      refine congrArg _ (funext fun b => ?_)
      cases b <;> simp [out]
    · rw [PMF.pure_map, update_eq_self]
  · rw [post_settled h hs, rest_bind a _ _ fun _ _ c d => f c d]
    simp only [lazy, hx, if_true, hc, Option.some.injEq, f, eq_comm (a := v.chal)]
    split_ifs with t
    swap
    · rw [PMF.pure_bind, post_settled h hs]; rfl
    have h4 : u.z a = none := by_contra fun t => hx.2.2.2.1 (h.shown a t).2
    have e1 (ψ) : merge (u.Read a v.chal) (u.seen.lows a) ψ = v.low := funext fun i => (if_pos (hr _)).trans (congrFun h2.symm i)
    have e2 (z) : post ball k { u with seen := u.seen.note (.verdict a v) z, z := update u.z a z } a =
        (z.elim (asked k u.seen a v) .pure).map fun z => ⟨u.value a, v.chal, v.top, v.low, z⟩ := by
      rw [post_rounded (by exact h.counted.settled hs)]
      have e3 (w) : Lazy.fill { u with seen := u.seen.note (.verdict a v) z, z := update u.z a z } a w = v.top :=
        (Lazy.fill_settled (by exact hs) w).trans h1.symm
      have e4 : Lazy.answer { u with seen := u.seen.note (.verdict a v) z, z := update u.z a z } a = .pure (u.value a) := if_pos hs
      have e5 (ψ) : merge (Lazy.Read { u with seen := u.seen.note (.verdict a v) z, z := update u.z a z } a v.chal)
        ((u.seen.note (.verdict a v) z).lows a) ψ = v.low := e1 ψ
      simp only [e3, e4, PMF.pure_bind, PMF.bind_const, Lazy.rest, t, e5, Lazy.response, update_self]
      rfl
    have e6 : u.rest ball k a (u.arc a) (u.value a) = (asked k u.seen a v).map fun z => ⟨u.value a, v.chal, v.top, v.low, z⟩ := by
      simp only [Lazy.rest, t, e1, PMF.bind_const, Lazy.response, h4, ← h1]
      rfl
    refine ext_mean fun g => ?_
    simp only [e6, e2, Seen.reply, mean_bind, mean_map, mean_bind']
    rw [mean_comm]
    refine congrArg _ (funext fun b => ?_)
    cases b <;> simp [out]
  · simp only [lazy, hx, if_true] at hr
    split_ifs at hr
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact (post_other (u := { u with seen := u.seen.note (.verdict a v) y }) hb 0 0 y 0).2.2.trans (post_plain h hx y b trivial)
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]

theorem early_cell (x : Ask p) (u : Lazy p) (h : Sound N u) : EarlyCell N ball k u x := by
  by_cases hx : u.seen.Allows N x
  swap
  · exact early_refused hx
  cases x with
  | key => exact early_key
  | round => exact early_round h hx
  | top => exact early_top h hx
  | settle => exact early_settle h hx
  | low => exact early_low h hx
  | verdict => exact early_verdict h hx
  | check a v =>
    exact early_arc h hx hx.1 (if_pos hx) (fun w => (v.Early (p := p) w (u.seen.lows a),
      if ∀ i, p.Inside i (u.seen.lows a i) then some (ditherOf w ((u.seen.turn a).getD 0) (u.seen.lows a)) else none)) rfl
      (fun m => (if_pos hx).trans (PMF.pure_map ..)) fun _ => trivial
  | truth a v =>
    exact early_arc h hx hx.1.1 (if_pos hx) (fun w => v.top = w ∧ v.low = u.seen.lows a ∧ u.seen.masks a = some (v.kit, v.chal, v.mask)) rfl
      (fun m => (if_pos hx).trans (PMF.pure_map ..)) fun _ => trivial
  | _ => exact early_idle h hx (if_pos hx) (fun m => if_pos hx) fun _ => trivial

theorem earlyLazy : EarlyLazy := fun _ N ball k D =>
  lawWith_late_start (L := lazy N ball k) (pr := (·.seen)) (post := post ball k) (Sound N) Sound.keeps early_cell D {} _ .start fun _ => if_pos rfl

end MoulinCores.Close
