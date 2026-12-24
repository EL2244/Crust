import Sylvanite.Proof.Math.Passwords.Sealed.Echo
import Sylvanite.Proof.Math.Passwords.Sealed.Lin
import Sylvanite.Proof.Math.Passwords.Sealed.Twin
import Sylvanite.Proof.Math.Passwords.WebRaid.HallSlip
import Sylvanite.Proof.Math.Passwords.InstRaid
/-! Secrecy of data keys on the whole web server, from the raid and binding. -/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model Harden Web Privacy
open Sylvanite.Comp hiding pure
variable [Raid.Channel] {K St SK α ι Leak : Type} {M : Model Bytes H} {T : Scheme Bytes H Leak} {hard}
  {shape : Bytes → Option Shape} {rates : Rate × Rate} {tenant : Bytes} {tested : Bytes → Bool}

/-- A verdict that reads neither `forged` nor the counts of hash queries. -/
structure Blind (E : α → Raid.Site Unit Unit Unit → Prop) : Prop where
  forged : ∀ a s f, E a { s with forged := f } ↔ E a s
  counts : ∀ a s c, c.map Prod.fst = s.corrupt.map Prod.fst → (E a { s with corrupt := c } ↔ E a s)

omit [Raid.Channel] in
theorem Agree.view {b u : Raid.Site K St SK} (h : Agree b u) : b.view = { u.view with forged := b.forged } := by
  have e := h.share
  have e₁ : b.secrets = u.secrets := by rw [← e]; rfl
  have e₂ : b.asked = u.asked := by rw [← e]; rfl
  have e₃ : b.corrupt = u.corrupt := by rw [← e]; rfl
  have e₄ : b.calls = u.calls := by rw [← e]; rfl
  simp only [Raid.Site.view, e₁, e₂, e₃, e₄, h.pw, h.mine, h.exposed, h.stolen, h.tried, h.lost]

omit [Raid.Channel] in
theorem rel_init : Rel tenant ({} : State K St SK) {} {} :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, nofun, .nil, fun x => absurd rfl x, rfl, nofun⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, .nil, ⟨rfl, fun _ => .inl ⟨rfl, rfl⟩, nofun⟩, .nil, .inr rfl⟩

variable {E : α → Raid.Site Unit Unit Unit → Prop} (hE : Blind E) {ok} (hM : M.Pointwise ok) (hd : Steady T)
  (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20) (real : Bool) (A : Adv M Leak Op Op.Ans α)
include hE hM hd hs

/-- The game is within the probability of a slip of the layer over the raid. -/
theorem kept_calm (w : ∀ {K St SK}, ι × Bool → Raid.Site K St SK → Prop) :
    let P := (kept shape rates tenant tested real fun a s => E a s.book.view ∧ s.first = none).play T hard A true
    let C := veiling shape tenant tested real false
    let Q := (C.flat (calm shape rates @w false) (false, {})).pr T hard A fun a s => E a s.2.2.view ∧ s.1.2.Whole ∧ s.2.1 = false
    let β := (hall shape rates true fun (_ : Unit) s => s.slipped).play T hard ((fun _ => ()) <$> C.full T hard A) true
    P ≤ Q + β ∧ Q ≤ P + β := by
  intro P C Q β
  let G := kept shape rates tenant tested real fun a s => E a s.book.view ∧ s.first = none
  let Z := hall shape rates true fun (_ : Unit) s => s.slipped
  let F₀ := G.flat (K := T.CK) (St := T.St) (SK := T.SK) ({}, {})
  let F₁ := C.flat (K := T.CK) (St := T.St) (SK := T.SK) Z {}
  let F₂ := C.flat (K := T.CK) (St := T.St) (SK := T.SK) (calm shape rates @w false) (false, {})
  have eP : P = F₀.pr T hard A (G.judge · ·) := Game.flat_play T hard (g := G) rfl A
  have eβ : β = F₁.pr T hard A fun _ s => Z.judge () s.2 := Cast.flat_play T hard C (g := Z) rfl A fun _ => ()
  have j (a) (s : State T.CK T.St T.SK × Veil) : G.judge a s = true ↔ (E a s.1.book.view ∧ s.1.first = none) ∧ s.2.Whole := by
    simp only [G, kept, decide_eq_true_eq]
  have j' (s : Hall T.CK T.St T.SK) : Z.judge () s = true ↔ s.slipped := @decide_eq_true_iff _ (Classical.propDecidable _)
  have u₁ := Flat.until (F := F₀) (F' := F₁) (hard := hard) hM (fun s t => s.2 = t.1.2 ∧ Rel tenant s.1 t.1.1 t.2) (fun _ => False)
    (fun _ => False) ⟨rfl, rel_init⟩ (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    (by
      rintro q ⟨s, v⟩ ⟨⟨w, _⟩, t⟩ ⟨rfl, h⟩ - -
      intro O l
      erw [ev_map]
      exact Lift.map_right (Till.of_echo (B := fun _ => False) (B' := fun _ => False) hd
        (veiled_over (tested := tested) (rates := rates) (win := fun (_ : Unit) s => s.slipped) hs real q v h) O l)) A
  have u₂ (B : Hall T.CK T.St T.SK → Prop) (B' : Bool × Raid.Site T.CK T.St T.SK → Prop)
      (k : ∀ q s, B s → Bis (fun o _ => B o.2) (Z.step q s) (Z.step q s))
      (k' : ∀ q s, B' s → Bis (fun o _ => B' o.2) ((calm shape rates @w false).step q s) ((calm shape rates @w false).step q s))
      (x : ∀ s, s.stop = some none → B s) (y : ∀ s t u, s.stop = some (some u) → t.1 = true → B s ∨ B' t) :=
    Flat.until (F := F₁) (F' := F₂) (hard := hard) hM (fun s t => s.1 = t.1 ∧ t.2 = (false, s.2.site) ∧ s.2.stop = none)
      (B ·.2) (B' ·.2) ⟨rfl, rfl, rfl⟩ (fun q s h => .map (.over k _ h)) (fun q s h => .map (.over k' _ h))
      (by
        rintro q ⟨v, s⟩ ⟨_, _⟩ ⟨rfl, rfl, h⟩ - -
        refine .map ((Till.over (g := Z) (g' := calm shape rates @w false)
          (Φ := fun (s : Hall ..) (t : Bool × _) => t = (false, s.site) ∧ s.stop = none) k k' ?_ _ ⟨rfl, h⟩).mono
          (fun _ => id) (fun _ => id) fun _ _ z => .inr (.inr ⟨congrArg Prod.fst z.1, congrArg Prod.snd z.1, z.2⟩))
        rintro q s _ ⟨rfl, h⟩
        have := quiet_step shape rates (fun (_ : Unit) _ => True) q s h
        erw [calm_step] at this
        refine this.mono ?_
        rintro _ _ (z | ⟨_, z, z', -⟩ | z)
        exacts [.inl (x _ z), (y _ _ _ z z').imp_right .inl, .inr (.inr z)]) A
  let W (a : α) (s : F₁.σ) := E a s.2.site.view ∧ s.1.2.Whole ∧ s.2.stop = none
  rw [eP, eβ]
  constructor
  · refine ((u₁ _ fun a s => W a s ∨ Z.judge () s.2).1 ?_).trans ((F₁.pr_or ..).trans (add_le_add ((u₂ (·.stop ≠ none)
      (fun _ => False) (fun q s h => ?_) (fun _ _ h => h.elim) (fun _ h => by simp [h]) (fun _ _ _ h _ => .inl (by simp [h])) ..).1 ?_) le_rfl))
    · rintro a s _ t (h | h | ⟨rfl, e, h⟩) x
      exacts [h.elim, h.elim, by
        obtain ⟨⟨x, y⟩, z⟩ := (j ..).1 x
        rw [h.agree.view, hE.forged] at x
        exact (h.stops.imp ((j' _).2) fun c => ⟨x, e ▸ z, by rwa [y] at c⟩).symm]
    · obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 h
      exact (Hall.stop_keeps shape rates true q s e).mono fun _ _ y => by simp [y]
    · rintro a s _ t (h | h | ⟨rfl, e, e', -⟩) x
      exacts [(h x.2.2).elim, h.elim, by rw [e', ← e]; exact ⟨x.1, x.2.1, rfl⟩]
  · refine ((u₂ (·.stop = some none) (·.1 = true) (fun q s => Hall.stop_keeps shape rates true q s)
      (calm_frozen shape rates @w false) (fun _ => id) (fun _ _ _ _ => .inr) (fun a s => W a s ∨ s.2.stop = some none) _).2 ?_).trans
      ((F₁.pr_mono T hard A (E' := fun a s => ((W a s ∨ s.2.stop = some none) ∧ ¬ s.2.slipped) ∨ Z.judge () s.2)
        fun a s h => (em _).elim (fun x => .inr ((j' _).2 x)) fun x => .inl ⟨h, x⟩).trans
      ((F₁.pr_or ..).trans (add_le_add ((u₁ ..).2 ?_) le_rfl)))
    · rintro a s _ t (h | h | ⟨rfl, e, e', h⟩) x
      exacts [.inr h, by simp [x.2.2] at h, .inl (by rw [e', ← e] at x; exact ⟨x.1, x.2.1, h⟩)]
    · rintro a s _ t (h | h | ⟨rfl, e, h⟩) ⟨x, n⟩
      exacts [h.elim, h.elim, by
        have c := h.stops.resolve_left n
        rcases f : s.1.first with _ | b <;> rw [f] at c
        · have x := x.resolve_right fun y => by simp [show t.2.stop = none from c] at y
          exact (j ..).2 ⟨⟨by rw [h.agree.view, hE.forged]; exact x.1, f⟩, e ▸ x.2.1⟩
        · obtain ⟨_, c, -⟩ := c
          rcases x with x | x
          exacts [by simp [x.2.2] at c, by simp [x] at c]]

omit hE hM hd hs in
theorem raid_mapped {β} (f : α → β) (w : ∀ {K St SK}, β → Raid.Site K St SK → Prop) (w' : ∀ {K St SK}, α → Raid.Site K St SK → Prop)
    (e : ∀ {K St SK} a (s : Raid.Site K St SK), w (f a) s ↔ w' a s) (A : Adv M Leak Raid.Op Raid.Op.Ans α) :
    (Raid.raid shape rates real @w).play T hard (f <$> A) = (Raid.raid shape rates real @w').play T hard A ∧
    (Raid.raid shape rates real @w).still.play T hard (f <$> A) = (Raid.raid shape rates real @w').still.play T hard A := by
  have e' : @w' = fun _ _ _ a s => w (f a) s := by funext _ _ _ a s; exact propext (e a s).symm
  subst e'
  constructor <;> rw [Game.play_mapped, Game.play_whole, Game.whole, Game.whole] <;> congr 4 <;> funext q s <;>
    rcases q with _ | _ | _ <;> rfl

omit hE hM hd hs in
theorem swapper_bounds (st : Affords T hard (fun _ => 1) lazyPrice) {b m} (hb : Op.weights.Bounds A b)
    (hm : Calls A (Sum.elim Op.fee fun _ => 0) m) :
    Raid.Op.weights.Bounds (swapper shape T hard tenant tested A) (b.playing m) := by
  have a := veiling_bounds (shape := shape) (tenant := tenant) (tested := tested) T hard true true st hb hm
  have c := quietly_bounds (A := (fun o => (o.1, @decide o.2.2.Whole (Classical.propDecidable _))) <$> _)
    ⟨a.hash.map _, a.keys.map _, a.thefts.map _, a.own.map _, a.calls.map _, a.pos⟩
  exact ⟨c.hash.map _, c.keys.map _, c.thefts.map _, c.own.map _, c.calls.map _, c.pos⟩

omit hM hd hs in
theorem swapper_play : (Raid.raid shape rates real fun (x : α × Bool) s => E x.1 s.view ∧ x.2).play T hard
      (swapper shape T hard tenant tested A) true =
    ((veiling shape tenant tested true true).flat (calm shape rates (fun (x : (α × Bool) × Bool) s => E x.1.1 s.view ∧ x.1.2 ∧ x.2 = false)
      real) (false, {})).pr T hard A fun a s => E a s.2.2.view ∧ s.1.2.Whole ∧ s.2.1 = false := by
  rw [(Raid.untimed shape rates real _ fun a s c e => and_congr (hE.counts a.1 s.view c e) .rfl).play, swapper]
  refine Eq.trans ?_ ((Cast.flat_play T hard (veiling shape tenant tested true true)
    (g := calm shape rates (fun (x : (α × Bool) × Bool) s => E x.1.1 s.view ∧ x.1.2 ∧ x.2 = false) real) (t := (false, {})) rfl A
    fun o => (o.1, @decide o.2.2.Whole (Classical.propDecidable _))).trans ?_)
  · rw [calm_play]
    exact congrFun (congrArg _ (raid_mapped real _ _ _ (fun _ _ => by simp) _).2) _
  · congr 1; funext a s
    simp only [calm, Raid.raid, decide_eq_true_eq]

omit hM hd in
/-- Each world is within the binding term `δ` of the raid against `swapper`. -/
theorem kept_near {Γ : Played M Leak} (st : Stand T hard Γ) {work δ} (h : Binding Γ shape work δ) {b m}
    (hb : Op.weights.Bounds A b) (hm : Calls A (Sum.elim Op.fee fun _ => 0) m) :
    let b := b.playing m
    adv (Γ (kept shape rates tenant tested real fun a s => E a s.book.view ∧ s.first = none) A)
      (Γ (Raid.raid shape rates real fun (x : α × Bool) s => E x.1 s.view ∧ x.2) (swapper shape T hard tenant tested A)) ≤
      δ b.calls (work { b.playing (2 ^ 41 * b.keys + 2 ^ 25 * b.calls) with own := b.calls }) := by
  obtain ⟨ok, hM⟩ := st.point
  have v {K St SK K' St' SK'} (f : K → K') (g : St → St') (h : SK → SK') (s : Raid.Site K St SK) : (s.map f g h).view = s.view := by
    simp [Raid.Site.view, Raid.Site.map, Function.comp_def]
  rw [st.play (kept_linear _ _ _ _ _ _ fun _ _ _ _ _ => and_congr (by rw [State.map, v]) Option.map_eq_none_iff),
    st.play (Raid.raid_linear _ _ _ _ fun _ _ _ _ _ => by rw [v])]
  have a := veiling_bounds (shape := shape) (tenant := tenant) (tested := tested) T hard real false st.affords hb hm
  have z := slipped_le shape rates T hard st h ((fun _ => ()) <$> _)
    ⟨a.hash.map _, a.keys.map _, a.thefts.map _, a.own.map _, a.calls.map _, a.pos⟩
  have k := kept_calm (rates := rates) (tenant := tenant) (tested := tested) (hard := hard) hE hM st.steady hs real A
    (fun (x : (α × Bool) × Bool) s => E x.1.1 s.view ∧ x.1.2 ∧ x.2 = false)
  dsimp only at k
  rw [adv, swapper_play hE]
  cases real
  · erw [twin_pr shape tenant tested rates _ hM A fun a s => E a s.view] at k
    exact sup_le (tsub_le_iff_left.2 (k.1.trans (add_le_add le_rfl z))) (tsub_le_iff_left.2 (k.2.trans (add_le_add le_rfl z)))
  · erw [true_pr tenant tested _ _] at k
    exact sup_le (tsub_le_iff_left.2 (k.1.trans (add_le_add le_rfl z))) (tsub_le_iff_left.2 (k.2.trans (add_le_add le_rfl z)))

omit [Raid.Channel] hE hM hd hs in
theorem Blind.fair (hE : Blind E) (g p) : Blind fun a s => E a s ∧ s.Fair false g g p :=
  ⟨fun a s f => and_congr (hE.forged a s f) .rfl, fun a s c e => and_congr (hE.counts a s c e) (s.fair_untimed c e ..)⟩

omit hM hd in
/-- Both worlds, from a bound `x` in the raid with any verdict. -/
theorem kept_told {Γ : Played M Leak} (st : Stand T hard Γ) {work δ} (h : Binding Γ shape work δ) {b m g p x}
    (hb : Op.weights.Bounds A b) (hm : Calls A (Sum.elim Op.fee fun _ => 0) m)
    (hx : let G := Raid.told shape rates false g p fun (x : α × Bool) s => E x.1 s ∧ x.2
      adv (Γ (G false) (swapper shape T hard tenant tested A)) (Γ (G true) (swapper shape T hard tenant tested A)) ≤ x) :
    let b := b.playing m
    let G r := kept shape rates tenant tested r fun a s => E a s.book.view ∧ s.book.Fair false g g p ∧ s.first = none
    adv (Γ (G false) A) (Γ (G true) A) ≤
      x + 2 * δ b.calls (work { b.playing (2 ^ 41 * b.keys + 2 ^ 25 * b.calls) with own := b.calls }) := by
  have k r := kept_near (rates := rates) (tenant := tenant) (tested := tested) (hE.fair g p) hs r A st h hb hm
  simp only [Raid.fair_view, and_assoc] at k
  simp only [Raid.told, and_right_comm (c := Raid.Site.Fair ..), and_assoc] at hx
  exact (adv_via (k false) (k true) hx).trans_eq (by rw [add_assoc, two_mul])

omit hE hM hd in
theorem guarded {Γ : Played M Leak} {o : Oprf M Leak} {work work' μ δ δ' off} (st : Stand T hard Γ)
    (h : Raid.Secure Γ shape o work μ δ off) (h' : Binding Γ shape work' δ') :
    Guarded shape Γ o work μ δ (fun b => δ' b.calls (work' { b.playing (2 ^ 41 * b.keys + 2 ^ 25 * b.calls) with own := b.calls }))
      fun tenant tested A => (fun x => x.1 && x.2) <$> swapper shape T hard tenant tested A := by
  intro rates tenant tested g p A b m t y x b' A' z
  have c := swapper_bounds (shape := shape) (tenant := tenant) (tested := tested) A st.affords x y
  have cv : o.Covers Raid.Op.weights b' t A' := ⟨⟨c.hash.map _, c.keys.map _, c.thefts.map _, c.own.map _, c.calls.map _, c.pos⟩, z⟩
  refine ⟨cv, kept_told (E := fun (a : Bool) _ => a) ⟨fun _ _ _ => .rfl, fun _ _ _ _ => .rfl⟩ hs A st h' x y ?_⟩
  have e r : Γ (Raid.told shape rates false g p (fun (x : Bool × Bool) _ => x.1 ∧ x.2) r) (swapper shape T hard tenant tested A) =
      Γ (Raid.sealed shape rates false g p r) A' := by
    rw [st.play (Raid.told_linear _ _), st.play (Raid.sealed_linear shape rates false g p r)]
    exact (raid_mapped r _ _ _ (fun _ _ => by simp) _).1.symm
  simp only [e]
  exact h.sealed rates false g p A' b' t nofun cv

end Sylvanite.Pw.Yard
