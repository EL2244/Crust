import Ml87.Glaze.Centred.Proof.Plants.OrderedCalls
-- A copy of `Glaze.Centred.Proof.Plants.OrderedLate` at the constants of ML-DSA-87.
/-! # Calls in order: the calls of rounds 3 to 5 -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}
  {n : Numbers} {Qr : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ}
variable {L : Lists Γ} {g : Top π D test} {P : Party Γ.ρ → Run π Γ.ρ → Prop} {s : State π D R R₀} {i : Party Γ.ρ} {run : ℕ} {r : Run π Γ.ρ} {cm kid : Dig}

theorem side {m m' : Mach π D R} (apart : ∀ r', P i r' → r'.cm ≠ r.cm) (o : m.owner (r.sid, i) = some r.cm) (e : m'.owner = m.owner) :
    ∀ y ∈ some (r.sid, i), ∀ r', P y.2 r' → m.owner y ≠ some r'.cm ∧ m'.owner y ≠ some r'.cm := fun y hy r' p => by
  cases hy; simpa [e, o] using (apart r' p).symm
theorem secrets_ne (h : Neat C 5 s) {sid l x} (o : s.1.owner (r.sid, i) = some r.cm) (o' : s.1.owner (sid, l) = some x) (e : (sid, l) ≠ (r.sid, i)) : (l, x) ≠ (i, r.cm) := fun c => by
  cases c
  have a := (h.2.owner ..).1 (h.1.owner ▸ o); have b := (h.2.owner ..).1 (h.1.owner ▸ o')
  exact e (by rw [Option.some.inj (b.symm.trans a)])
theorem ok_draw (h : Mid C L g P s) (hi : i ∉ C) (apart : ∀ r', P i r' → r'.cm ≠ r.cm) (o : s.1.owner (r.sid, i) = some r.cm) (met : (i, r.cm) ∈ s.1.met)
    (new : (r.sid, i) ∉ s.1.drawn) {y} (hy : s.1.opened r.sid i = some y) (cms : y.2.cms = r.cms) {coins} (co : ∀ l, s.2.1.2 (.pub (.coin l (coins l))) = some (r.cms l))
    (a : s.2.1.2 (.pub (.toss r.sid coins)) = some (r.a.1, r.salt)) (b : s.2.1.2 (.pub (.matrix r.a.1)) = some r.a.2) :
    Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.draw r coins))) s fun ok s' => Mid C L g P s' ∧ s'.1.Mine i r ∧ s'.1.made (r.sid, i) = none ∧
      (i, r.cm) ∈ s'.1.tossed ∧ (ok → (r.sid, i) ∈ s'.1.passed) := by
  have all (l) (hl : l ∉ C) : s.1.opened r.sid l ≠ none := by
    obtain ⟨c, e, -⟩ := h.neat.2.met (by omega) i r.cm r.sid (h.neat.1.met _ _ met) ((h.neat.2.owner ..).1 (h.neat.1.owner ▸ o)) l hl
    exact h.base.greeted _ _ (by simp [h.neat.1.owner, e])
  have num := h.base.full _ all
  have eq : coins = s.1.coins r.sid := funext fun l => by
    by_cases hl : l ∈ C
    · exact h.sound.coins _ num l hl i y hy _ (cms ▸ co l)
    · obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 (all l hl)
      obtain ⟨-, -, c, d⟩ := h.neat.1.opened _ _ _ hy'
      have := h.sound.apart (.coin l (coins l)) (.coin l y'.1) _ (co l) (by rw [← cms, d i y hy, c]; exact (h.base.opened _ _ _ hy').1)
      rw [h.base.coins _ num l hl y' hy']; injection this
  have sd (x) (hx : x ∈ s.1.seed r.sid) : x = (r.salt, r.a) := by
    obtain ⟨c, d⟩ := h.base.seed _ _ hx
    have e := Option.some.inj ((eq ▸ a).symm.trans c)
    have e' : r.a.1 = x.2.1 := (Prod.ext_iff.1 e).1
    exact Prod.ext (Prod.ext_iff.1 e).2.symm (Prod.ext e'.symm (Option.some.inj ((e' ▸ d).symm.trans b)))
  have un : s.1.made (r.sid, i) = none := by_contra fun c => new (h.neat.1.passed (h.neat.1.made _ c))
  refine ok_gives h ⟨hi, o, met, num, eq, new, sd⟩ (draw_one (U := U) (run := run) a b) (G := fun a _ => ∃ d, a.2 = { s.1 with secrets := update s.1.secrets (i, r.cm) { s.1.secrets (i, r.cm) with key := d } })
    (fun x hx => gives_draw (U := U) (run := run) r coins x (by rw [draw_one a b]; exact hx)) fun ok m w gr ⟨d, e⟩ nt so => ?_
  cases e
  have c := h.base.grows gr
  have sec (x) : (update s.1.secrets (i, r.cm) { s.1.secrets (i, r.cm) with key := d } x).coin = (s.1.secrets x).coin ∧
      (update s.1.secrets (i, r.cm) { s.1.secrets (i, r.cm) with key := d } x).op = (s.1.secrets x).op := by
    by_cases e : x = (i, r.cm) <;> simp [e]
  refine ⟨⟨nt, so, ⟨fun l x t => ?_, c.opened, c.greeted, c.coins, c.full, fun sid x t => ?_, fun sid l com x t t' => ?_, c.parts, c.record⟩,
    h.rest.frame (o := some (r.sid, i)) h.neat.1 ?_ gr (side apart o rfl) (fun _ _ => rfl) (fun _ _ => .inl) fun _ _ => .inl, h.tie.same rfl rfl⟩,
    ⟨o, update_self ..⟩, un, tossed_of (s := s) h.neat o, fun k => .inr ⟨k, rfl⟩⟩
  · have := c.coin l x t; rwa [← (sec _).1] at this
  · by_cases e : sid = r.sid
    · subst e; simp only [Mach.after, update_self, Option.some.injEq] at t; subst t; exact ⟨gr _ _ (eq ▸ a), gr _ _ b⟩
    · exact c.seed sid x (by simpa [Mach.after, e] using t)
  · have := c.made sid l com x t t'; rwa [← (sec _).2] at this
  · constructor <;> try simp +contextual [Mach.after]
    intro sid x x' x'' hx
    by_cases e : sid = r.sid
    · subst e; rw [update_self, sd _ hx]
    · simp [e, hx]
theorem ok_commit (h : Mid C L g P s) (hi : i ∉ C) (apart : ∀ r', P i r' → r'.cm ≠ r.cm) (o : s.1.Mine i r) (ps : (r.sid, i) ∈ s.1.passed) (new : s.1.made (r.sid, i) = none) :
    Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.commit r))) s fun com s' => Mid C L g P s' ∧ s'.1.Mine i r ∧ s'.1.made (r.sid, i) = some com ∧
      (r.sid, i) ∉ s'.1.checked ∧ (r.sid, i) ∉ s'.1.showed ∧ ∀ l, (r.sid, i, l) ∉ s'.1.told := by
  have shut : s.1.echo r.sid = none := by_contra fun c => ((h.neat.1.echo _).2 c).2 i hi new
  refine ok_gives h ⟨hi, o, ps, new⟩ rfl (gives_commit (U := U) (run := run) r) fun com m w gr ⟨op, e, k⟩ nt so => ?_
  dsimp only at e k; subst e
  have c := h.base.grows gr
  refine ⟨⟨nt, so, ⟨fun l x t => ?_, c.opened, c.greeted, c.coins, c.full, c.seed, fun sid l v x t t' => ?_, fun sid p l v t hl t' => ?_, c.record⟩,
    h.rest.frame (o := some (r.sid, i)) h.neat.1 ?_ gr (side apart o.1 rfl) (fun _ _ => rfl) (fun _ _ => .inl) fun _ _ => .inl, h.tie.same rfl rfl⟩,
    o, update_self .., fun a => h.neat.1.checked _ a new, fun a => (h.neat.1.showed _ a).1 shut, fun l a => h.neat.1.told _ _ _ a new⟩
  · have := c.coin l x t
    rwa [← show (update s.1.secrets (i, r.cm) { s.1.secrets (i, r.cm) with op } (l, x)).coin = (s.1.secrets (l, x)).coin by
      by_cases e : (l, x) = (i, r.cm) <;> simp [e]] at this
  · by_cases e : (sid, l) = (r.sid, i)
    · cases e; cases o.1.symm.trans t'
      simp only [Mach.after, update_self, Option.some.injEq] at t; subst t
      rwa [← show (update s.1.secrets (i, r.cm) { s.1.secrets (i, r.cm) with op } (i, r.cm)).op = op by rw [update_self]] at k
    · have := c.made sid l v x (by simpa [Mach.after, update_of_ne e] using t) t'
      rwa [← update_of_ne (secrets_ne h.neat o.1 t' e) { s.1.secrets (i, r.cm) with op } s.1.secrets] at this
  · have e : (sid, l) ≠ (r.sid, i) := fun e => by cases e; simpa [Mach.after, (h.neat.1.echo _).1.1 shut] using t
    exact c.parts sid p l v t hl (by simpa [Mach.after, update_of_ne e] using t')
  · constructor <;> try simp +contextual [Mach.after]
    intro sid l x hx
    rwa [update_of_ne fun e => by cases e; simp [new] at hx]
theorem ok_agree (h : Mid C L g P s) (hi : i ∉ C) (o : s.1.Mine i r) (md : s.1.made (r.sid, i) ≠ none) {l} (hl : l ≠ i) (new : (r.sid, i, l) ∉ s.1.told) :
    Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.agree r l))) s fun _ s' => Mid C L g P s' ∧ Calm s.1 s'.1 ∧ s'.1.told = insert (r.sid, i, l) s.1.told := by
  refine ok_gives h ⟨hi, o, md, hl, new⟩ rfl (gives_agreeing (U := U) r true l) fun a m w gr e nt so => ?_
  cases e
  have c : Calm s.1 (s.1.after C (.act i run (.agree r l)) a) := by constructor <;> rfl
  exact ⟨⟨nt, so, (h.base.grows gr).calm c, h.rest.calm h.neat.1 c gr rfl, h.tie.same rfl rfl⟩, c, rfl⟩
theorem ok_check (h : Mid C L g P s) (hi : i ∉ C) (apart : ∀ r', P i r' → r'.cm ≠ r.cm) (o : s.1.Mine i r) (md : s.1.made (r.sid, i) ≠ none) (new : (r.sid, i) ∉ s.1.checked) (a) :
    Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.check r a))) s fun ok s' => Mid C L g P s' ∧ s'.1.Mine i r ∧ s'.1.made = s.1.made ∧ s'.1.showed = s.1.showed ∧
      (ok → ∀ l ∉ C, s.1.made (r.sid, l) ≠ none) := by
  refine ok_gives h ⟨hi, o, md, new⟩ rfl (gives_check (U := U) (run := run) r a) fun ok m w gr e nt so => ?_
  cases e
  have c := h.base.grows gr
  refine ⟨⟨nt, so, ⟨c.coin, c.opened, c.greeted, c.coins, c.full, c.seed, c.made, c.parts, c.record⟩,
    h.rest.frame (o := some (r.sid, i)) h.neat.1 (by constructor <;> simp +contextual [Mach.after]) gr (side apart o.1 rfl) (fun _ _ => rfl) (fun _ _ => .inl) fun _ _ => .inl,
    h.tie.same rfl rfl⟩, o, rfl, rfl, fun k l hl => ?_⟩
  by_cases e : l = i
  exacts [e ▸ md, h.neat.1.told _ _ _ (by_contra fun t => so.sent (.inr ⟨k, l, hl, e, t⟩))]
theorem ok_open (h : Mid C L g P s) (hi : i ∉ C) (apart : ∀ r', P i r' → r'.cm ≠ r.cm) (o : s.1.Mine i r) (md : s.1.made (r.sid, i) = some r.com) (own : r.coms i = r.com)
    (new : (r.sid, i) ∉ s.1.showed) (all : ∀ l ∉ C, s.1.made (r.sid, l) ≠ none) (five : r.round = 5) : Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.open r))) s
      fun _ s' => Mid C (update L (r.sid, i) r.coms) g P s' ∧ Held (update L (r.sid, i) r.coms) s'.1 i r := by
  refine ok_gives h ⟨hi, o, md, own, new, all⟩ (by simp only [answer, open_low le_rfl]) (G := _) (by simp only [answer, open_low le_rfl]; exact gives_open r) fun a m w gr e nt so => ?_
  have c := h.base.grows gr
  have lists : ∀ y ∈ s.1.showed, update L (r.sid, i) r.coms y = L y := fun y hy => update_of_ne (fun e : y = (r.sid, i) => new (e ▸ hy)) ..
  obtain ⟨-, e⟩ | ⟨shut, op, e⟩ := e <;> cases e
  · exact ⟨⟨nt, so, ⟨c.coin, c.opened, c.greeted, c.coins, c.full, c.seed, c.made, c.parts, c.record⟩,
      h.rest.frame (o := some (r.sid, i)) h.neat.1 (by constructor <;> simp +contextual [Mach.after]) gr (side apart o.1 rfl) lists (fun _ _ => .inl) fun _ _ => .inl,
      h.tie.same rfl rfl⟩, tossed_of (s := s) h.neat o.1, by omega, by omega, by omega, fun _ => ⟨o, own ▸ md, Set.mem_insert .., fun a => new (h.neat.1.filed a), update_self ..⟩⟩
  refine ⟨⟨nt, so, ⟨c.coin, c.opened, c.greeted, c.coins, c.full, c.seed, c.made, fun sid p l v t hl t' => ?_, c.record⟩,
    h.rest.frame (o := some (r.sid, i)) h.neat.1 ?_ gr (side apart o.1 rfl) lists (fun _ _ => .inl) fun sid e t => ?_,
    h.tie.same rfl rfl⟩, tossed_of (s := s) h.neat o.1, by omega, by omega, by omega, fun _ => ⟨o, own ▸ md, Set.mem_insert .., fun a => new (h.neat.1.filed a), update_self ..⟩⟩
  · by_cases e : sid = r.sid
    · subst e
      simp only [Mach.after, update_self, Option.some.injEq] at t; subst t
      obtain ⟨x, hx, -⟩ := (h.neat.1.drawn _ _ (h.neat.1.passed (h.neat.1.made _ (all l hl)))).2
      exact ⟨_, c.made _ _ _ _ t' (by rw [Option.mem_def.1 hx]; rfl)⟩
    · exact c.parts sid p l v (by simpa [Mach.after, e] using t) hl t'
  · constructor <;> try simp +contextual [Mach.after]
    intro sid x y hx
    rwa [update_of_ne fun e => by subst e; simp [shut] at hx]
  · by_cases c : sid = r.sid
    · subst c; simp only [Mach.after, update_self, Option.some.injEq] at t; subst t; exact .inr ⟨i, Set.mem_insert .., update_self ..⟩
    · exact .inl (by simpa [Mach.after, c] using t)
theorem outcome_congr {A} {x y : Party Γ.ρ → Opened₅} (h : ∀ l, (x l).1 = (y l).1 ∧ (x l).2.1 = (y l).2.1) : outcome A x = outcome A y := by simp only [outcome, h]
theorem ok_store (h : Mid C L g P s) (hi : i ∉ C) (apart : ∀ r', P i r' → r'.cm ≠ r.cm) (held : Held L s.1 i r) (five : r.round = 5) {ops} {lst : Dig} {v t}
    (co : ∀ l, s.2.1.2 (.pub (.commit r.sid l (ops l))) = some (r.coms l)) (out : outcome r.a.2 ops = some (v, t))
    (a : s.2.1.2 (.pub (.list r.sid r.coms)) = some lst) (b : s.2.1.2 (.pub (.id ⟨r.sid, lst, r.salt, r.a.1, v, t⟩)) = some kid) :
    Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.store r lst kid v t))) s fun _ s' => Mid C L g P s' ∧ Signed C L s'.1 s'.2.1.2 i kid := by
  obtain ⟨o, md, sh, new, ls⟩ := held.five five
  have one (x) (hx : x ∈ s.1.record kid) : x = ⟨r.sid, lst, r.salt, r.a.1, v, t⟩ := by
    have := h.sound.apart (.id _) (.id _) _ (h.base.record _ _ hx) b; injection this
  refine ok_gives h ⟨hi, o, sh, new, one, fun ⟨⟨e, he, ee⟩, gen⟩ => out ▸ outcome_congr fun l => ?_⟩ (store_one (U := U) (run := run) a b) (G := fun a _ => Still s.1 a.2)
    (fun x hx => gives_store (U := U) (run := run) r lst kid v t x (by rw [store_one a b]; exact hx)) fun _ m w gr e nt so => ?_
  · by_cases hl : l ∈ C
    · simp only [Mach.ops, if_pos hl, Option.mem_def.1 he, Option.elim_some, h.sound.echo _ e he l hl (ops l) (ee ▸ co l), and_self]
    · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 fun c => by simpa [Option.mem_def.1 he] using (h.neat.1.echo r.sid).1.2 c
      obtain ⟨x, hx⟩ := h.base.parts _ p l _ hp hl (gen l hl)
      have := h.sound.apart (.commit _ _ _) (.commit _ _ _) _ hx (co l)
      injection this with _ _ this
      simp only [Mach.ops, if_neg hl, hp, Option.elim_some, ← this, and_self]
  rw [show m = _ from e] at nt so ⊢
  have c := h.base.grows gr
  refine ⟨⟨nt, so, ⟨c.coin, c.opened, c.greeted, c.coins, c.full, c.seed, c.made, c.parts, fun k x hx => ?_⟩,
    h.rest.frame (o := some (r.sid, i)) h.neat.1 ?_ gr (side apart o.1 rfl) (fun _ _ => rfl) (fun _ _ => .inl) fun _ _ => .inl, h.tie.same rfl rfl⟩,
    _, update_self .., ?_⟩
  · by_cases e : k = kid
    · subst e; simp only [Mach.after, update_self, Option.some.injEq] at hx; subst hx; exact gr _ _ b
    · exact c.record k x (by simpa [Mach.after, e] using hx)
  · constructor <;> try simp +contextual [Mach.after, Set.subset_def]
    intro k x hx
    by_cases e : k = kid
    · subst e; simp [one x hx]
    · simp [e, hx]
  · dsimp only; rw [ls]; exact ⟨gr _ _ a, md, Set.mem_insert .., fun gen => .inr ⟨gen, rfl⟩⟩
theorem ok_sign (h : Mid C L g P s) (hi : i ∉ C) (sg : Signed C L s.1 s.2.1.2 i kid) :
    Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.sign (text kid i)))) s fun _ s' => Mid C L g P s' := by
  refine ok_gives h ⟨hi, trivial⟩ rfl (gives_map (G := fun a _ => a.2 = { s.1 with signed := (i, text kid i) :: s.1.signed }) (.via (·.elim) _) fun _ _ => rfl) fun a m w gr e nt so => ?_
  cases e
  have c : Calm s.1 (Mach.after C { s.1 with signed := (i, text kid i) :: s.1.signed } (.act i run (.sign (text kid i))) a) := by constructor <;> rfl
  refine ⟨nt, so, (h.base.grows gr).calm c, h.rest.frame h.neat.1 c.frame gr (by simp) (fun _ _ => rfl) (fun l k a => ?_) fun _ _ => .inl, h.tie.same rfl rfl⟩
  obtain e | a := List.mem_cons.1 a
  · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
    cases text_inj e; exact .inr (sg.frame h.neat.1 c.frame gr fun _ _ => rfl)
  · exact .inl a
theorem ok_load (h : Mid C L g P s) (hi : i ∉ C) (new : (i, kid) ∉ s.1.loaded) (all : ∀ l ∉ C, (l, text kid l) ∈ s.1.signed) :
    Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.load kid))) s fun _ s' => (Neat C 5 s' ∧ Sound C s' ∧ Base C s'.1 s'.2.1.2 ∧ Rest C L P s'.1 s'.2.1.2) ∧
      Calm s.1 s'.1 ∧ s'.1.loaded = insert (i, kid) s.1.loaded ∧ s'.1.logs = s.1.logs := by
  refine ok_gives h ⟨hi, new, fun l => kept_of h all⟩ rfl (G := fun a _ => a.2 = s.1) (.pure ⟨.refl _, rfl⟩) fun a m w gr e nt so => ?_
  cases e
  have c : Calm s.1 (s.1.after C (.act i run (.load kid)) a) := by constructor <;> rfl
  exact ⟨⟨nt, so, (h.base.grows gr).calm c, h.rest.calm h.neat.1 c gr rfl⟩, c, rfl, rfl⟩
theorem ok_session (h : Mid C L g P s) {y} (fits : s.1.Fits C n Qr (.act i run (.session kid y))) :
    Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run (.session kid y))) s fun o s' => (Neat C 5 s' ∧ Sound C s' ∧ Base C s'.1 s'.2.1.2 ∧ Rest C L P s'.1 s'.2.1.2) ∧
      Calm s.1 s'.1 ∧ s'.1.loaded = s.1.loaded ∧ s'.1.logs = update s.1.logs kid (.step i run y o [] :: s.1.logs kid) := by
  refine ok_gives h fits (by simp only [answer, session_low le_rfl]) (gives_session (U := U) (run := run) kid y) fun a m w gr e nt so => ?_
  rw [show m = _ from e] at nt so ⊢
  have c : Calm s.1 (Mach.after C { s.1 with register := m.register, stored := m.stored } (.act i run (.session kid y)) a) := by constructor <;> rfl
  exact ⟨⟨nt, so, (h.base.grows gr).calm c, h.rest.calm h.neat.1 c gr rfl⟩, c, rfl, rfl⟩
theorem ok_close (h : Mid C L g P s) (hon : ∃ l, l ∉ C) {x A M σ} (all : ∀ l ∉ C, (l, text kid l) ∈ s.1.signed) (a : s.2.1.2 (.pub (.id x)) = some kid)
    (b : s.2.1.2 (.pub (.matrix x.rho)) = some A) (fresh : ∀ i run r, g.1.Started i run (.sign r) → (plainRequest r).share = holding ((x.rho, A), x.t) → r.msg ≠ M) :
    Ok test C U n Qr z u X (call (R := Inner.Ans) (.close kid x A M σ)) s fun _ _ => True := by
  obtain ⟨l, hl⟩ := hon
  obtain ⟨y, hy, -⟩ := h.rest.signed l kid (all l hl)
  obtain rfl : y = x := by have := h.sound.apart (.id _) (.id _) _ (h.base.record _ _ hy) a; injection this
  obtain ⟨A', sd⟩ := (h.neat.1.record _ _ hy).2.2
  cases b.symm.trans (h.base.seed _ _ sd).2
  refine ok_call h.neat ⟨h.sound.once, hy, sd, fun j hj => ⟨kept_of h all hj, ?_⟩, fun j run t st e => ?_⟩ rfl Reach.any fun _ _ _ _ _ _ => trivial
  · obtain ⟨y', hy', -, md, -⟩ := h.rest.signed j kid (all j hj)
    cases hy.symm.trans hy'; exact h.neat.1.made _ (by simp [md])
  · obtain ⟨q, st', e'⟩ := (h.tie.logs kid).2.2 j run _ st
    cases e'; exact fresh j run q st' e

end Glaze.Game.Generated.Plants.Order
