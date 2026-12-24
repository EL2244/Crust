import Ml87.Glaze.Groups.Proof.Engine.IdealGate
-- A copy of `Ml87.Glaze.Joined.Proof.Wire.Script` for keys on small groups.
/-! # The echoes of a run in their order, and moves of one run -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Setup Mode Face World Crs Halt Next PartyProg Steps Echo Heard Results Var Quiet Moves next_bind next_quiet next_guard_bind fly_bind_run run_lift_bind)
open Moulin.Engine.Redraw (runAfter runAfter_same)
section
variable {G : Setup} {α β : Type}
/-- The code sends messages with these echoes, in this order, or it fails. -/
def Script : List (Option Echo) → PartyProg G (Option α) → Prop
  | [], P => ∀ z, Next P z → ∃ o, z = .inl o
  | e :: l, P => ∀ z, Next P z → z = .inl none ∨ ∃ m k, z = .inr (m, k) ∧ m.echo = e ∧ ∀ r, Script l (k r)
variable {l l' : List (Option Echo)}
theorem Script.fail : Script l (.ret none : PartyProg G (Option α)) := by
  cases l; exacts [fun _ h => by cases h; exact ⟨_, rfl⟩, fun _ h => by cases h; exact .inl rfl]
theorem Script.pure (a : α) : Script [] (Pure.pure a : Steps G α).run := fun _ h => by cases h; exact ⟨_, rfl⟩
theorem Script.bind {p : Steps G α} {f : α → Steps G β} (h : Script l p.run) (hf : ∀ a, Script l' (f a).run) : Script (l ++ l') (p >>= f).run := by
  suffices ∀ (P : PartyProg G (Option α)), Script l P → Script (l ++ l') (P >>= fun o => (OptionT.mk (Pure.pure o) >>= f : Steps G β).run) from by
    have := this p.run h; exact this
  clear h
  induction l with
  | nil =>
    intro P h
    have (z) (hz : Next (P >>= fun o => (OptionT.mk (Pure.pure o) >>= f : Steps G β).run) z) : z = .inl none ∨ ∃ a, Next (f a).run z := by
      rcases next_bind.1 hz with ⟨_ | a, -, q⟩ | ⟨m, k, q, -⟩
      · cases q; exact .inl rfl
      · exact .inr ⟨a, q⟩
      · obtain ⟨_, e⟩ := h _ q; cases e
    cases l' with
    | nil => exact fun z hz => (this z hz).elim (fun e => ⟨_, e⟩) fun ⟨a, q⟩ => hf a z q
    | cons => exact fun z hz => (this z hz).elim .inl fun ⟨a, q⟩ => hf a z q
  | cons e l ih =>
    intro P h z hz
    rcases next_bind.1 hz with ⟨o, q, u⟩ | ⟨m, k, q, rfl⟩
    · obtain e | ⟨_, _, e, -⟩ := h _ q <;> cases e
      cases u; exact .inl rfl
    · obtain e | ⟨_, _, e, a, b⟩ := h _ q <;> cases e
      exact .inr ⟨_, _, rfl, a, fun r => ih _ (b r)⟩
theorem Script.then {p : Steps G α} {f : α → Steps G β} (h : Script [] p.run) (hf : ∀ a, Script l (f a).run) : Script l (p >>= f).run := h.bind hf
theorem Script.lift {q : PartyProg G α} (h : Quiet q) : Script [] (OptionT.lift q : Steps G α).run := fun z hz => by
  obtain ⟨a, e⟩ := next_quiet (h.bind fun _ => Quiet.pure _) hz; exact ⟨a, e⟩
theorem Script.guard (c : Prop) [Decidable c] : Script [] (guard c : Steps G Unit).run := by unfold _root_.guard; split; exacts [.pure _, .fail]
theorem Script.fly (D : Moulin.Engine.Scene G) (j n m) : Script [m.echo] (D.exchange j n m).run := fun z h => by
  cases h; exact .inr ⟨_, _, rfl, rfl, fun r => (Script.guard _).then fun _ => .pure _⟩
theorem Script.opening (e v) : Script [some e] (Moulin.Engine.opening (G := G) e v).run := fun z h => by cases h; exact .inr ⟨_, _, rfl, rfl, fun r => .pure _⟩
/-- Each path of the program has `n` steps, or it ends with no output. -/
def Deep : ℕ → Moulin.Engine.Rounds G (Option Results) → Prop
  | n, .done o => o.isSome → n = 0
  | 0, .step .. => False
  | n + 1, .step toss _ _ k => toss = false ∧ ∀ h, Deep n (k h)
theorem Script.shows (D : Moulin.Engine.Scene G) (j σ given) {K : _ → Steps G β} (k0 : ∀ h seen, K (none, h, seen) = Alternative.failure) (k1 : ∀ out h seen, Script l (K (some out, h, seen)).run) :
    ∀ (p : Moulin.Engine.Rounds G (Option Results)) n h seen, Deep n p → Script (List.replicate n none ++ l) (D.shows j σ given p h seen >>= K).run
  | .done none, n, h, seen, _ => by simp only [Moulin.Engine.Scene.shows, LawfulMonad.pure_bind, k0]; exact .fail
  | .done (some out), n, h, seen, d => by
    obtain rfl : n = 0 := by cases n; exacts [rfl, d rfl]
    simp only [Moulin.Engine.Scene.shows, LawfulMonad.pure_bind]; exact k1 ..
  | .step _ _ v k, n + 1, h, seen, ⟨rfl, d⟩ => by
    simp only [Moulin.Engine.Scene.shows, LawfulMonad.bind_assoc]
    erw [run_lift_bind]
    exact fun z hz => by cases hz; exact .inr ⟨_, _, rfl, rfl, fun r => (Script.guard _).then fun _ => Script.shows D j σ given k0 k1 _ n _ _ (d _)⟩
/-- The echoes of a batch whose program has `n` steps. -/
def echoList (n : ℕ) : List (Option Echo) := [none, some .one, none] ++ (List.replicate n none ++ [some .two, none, some .three, none])
theorem Script.flies {D : Moulin.Engine.Scene G} {j n m e} {f : _ → Steps G β} (he : m.echo = e) (hf : ∀ r, Script l (f (r, D.took n r)).run) :
    Script (e :: l) (D.exchange j n m >>= f).run := fun z h => by
  rw [fly_bind_run] at h
  cases h
  exact .inr ⟨_, _, rfl, he, fun r => by simpa only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind] using (Script.guard (Moulin.Engine.Replied j n m r)).then fun _ => hf r⟩
theorem Script.quiet {q : PartyProg G α} {f : α → Steps G β} (h : Quiet q) (hf : ∀ a, Script l (f a).run) : Script l (OptionT.lift q >>= f).run := (Script.lift h).then hf
theorem Script.guards {c : Prop} [Decidable c] {f : Unit → Steps G β} (hf : ∀ a, Script l (f a).run) : Script l (_root_.guard c >>= f).run := (Script.guard c).then hf
theorem Script.tossed {e} {f : _ → Steps G β} (hf : ∀ a, Script l (f a).run) : Script (some e :: l) (Moulin.Engine.toss >>= fun c => Moulin.Engine.opening e c >>= f).run :=
  .quiet (.unif (Moulin.Engine.Coins G)) fun c => (Script.opening e c).bind hf
attribute [local irreducible] Moulin.Engine.family Moulin.Engine.elt Script in
theorem script_back (F : Moulin.Engine.Front G) (j x m mw me) : Script [none, some .three, none] (F.back j x m mw me Moulin.Engine.toss).run := by
  unfold Moulin.Engine.Front.back Moulin.Engine.Scene.finish
  simp only [LawfulMonad.bind_assoc]
  exact .guards fun _ => .quiet (.family fun _ => .family fun _ => .elt _ (.cube _)) fun _ => .quiet (.family fun _ => .family fun _ => .elt _ (.draw _)) fun _ =>
    .flies rfl fun _ => .tossed fun _ => .guards fun _ => .guards fun _ => .flies rfl fun _ => .guards fun _ => .pure _
attribute [local irreducible] Script in
theorem script_middle {D : Moulin.Engine.Scene G} {n j σ given lo r} (hn : Deep n (D.L.run r.body.cells r.g)) {f : _ → Steps G β} (hf : ∀ z, Script l (f z).run) :
    Script (List.replicate n none ++ some .two :: l) (D.middle j σ given lo r >>= f).run := by
  unfold Moulin.Engine.Scene.middle
  rw [LawfulMonad.bind_assoc]
  refine Script.shows D j σ given (fun _ _ => rfl) (fun out h seen => ?_) _ n _ _ hn
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  exact .tossed fun _ => hf _
attribute [local irreducible] Moulin.Engine.family Moulin.Engine.elt Script in
theorem script_party (D : Moulin.Engine.Scene G) (ht : D.t.to = none) {n} (hn : ∀ cells g, Deep n (D.L.run cells g)) (j x) : Script (echoList n) (D.party j x).run := by
  unfold Moulin.Engine.Scene.party Moulin.Engine.Scene.front Moulin.Engine.Scene.products Moulin.Engine.toss echoList
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  exact .flies rfl fun r1 => .quiet (.family fun _ => .family fun _ => .elt _ (.draw _)) fun ga => .quiet (.unif (Moulin.Engine.Coins G)) fun c => .flies rfl fun r2 =>
    .guards fun _ => .quiet (.unif (Fin 192 → Moulin.Engine.Cell → Fp)) fun u => .quiet (.family fun _ => .elt _ (.draw _)) fun pm => .guards fun _ =>
    .flies (by simp [Moulin.Engine.Scene.took, ht]) fun r3 => .guards fun _ => script_middle (by exact hn _ _) fun z => .quiet (.secrets _ _) fun _ => script_back ..
end

variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {a b : Lane (setup Γ C)}
theorem deep_rounds {G : Setup} (q : Request) (cells) : ∀ (ls : List (List (Fresh × ℕ))) t, Deep (ls.length + 3) (q.rounds (G := G) cells ls t)
  | [], _ => ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩⟩
  | _ :: ls, _ => ⟨rfl, fun _ => deep_rounds q cells ls _⟩
theorem deep_none {G : Setup} (n : ℕ) : Deep (G := G) n (.done none) := by cases n <;> nofun
theorem deep_layout (t : Moulin.Engine.Task (setup Γ C)) (cells g) : Deep ((request (order t)).R + 3) ((layout t).run cells g) := by
  show Deep _ (if _ then Request.program _ _ else _)
  unfold Request.program
  split_ifs
  exacts [length_plan _ ▸ deep_rounds .., deep_none _, deep_none _]
/-- The echoes of the runs of a task. -/
def echoes (t : Moulin.Engine.Task (setup Γ C)) : List (Option Echo) := echoList ((request (order t)).R + 3)
theorem length_echoes (t : Moulin.Engine.Task (setup Γ C)) : (echoes t).length = (request (order t)).R + 10 := by simp [echoes, echoList]
/-- The run is at its place in the order of echoes. -/
structure Timed (a : Lane (setup Γ C)) : Prop where
  wait : ∀ e k, a.wait = some (e, k) → (echoes a.dg.1)[a.dg.2.length]? = some e ∧ ∀ r, Script ((echoes a.dg.1).drop (a.dg.2.length + 1)) (k r).run
  kept : a.kept ≠ none → past a.dg = 7
theorem Timed.after {F : Face (setup Γ C)} {μ : Mode F} {P z} (hk : a.kept = none) (h : Script ((echoes a.dg.1).drop a.dg.2.length) P) (hl : a.dg.2.length ≤ (echoes a.dg.1).length) (hz : Next P z) :
    Timed (runAfter μ a z) := by
  obtain ⟨-, e2, -⟩ := runAfter_same (μ := μ) a z
  rcases hl.eq_or_lt with l | l
  · rw [List.drop_eq_nil_of_le l.ge] at h
    obtain ⟨o, rfl⟩ := h z hz
    refine ⟨fun e k q => ?_, fun _ => by rw [e2, past, l, length_echoes]; push_cast; ring⟩
    rcases o with _ | κ
    · cases q
    · simp only [runAfter] at q; split at q <;> cases q
  · rw [List.drop_eq_getElem_cons l] at h
    obtain rfl | ⟨m, k, rfl, e, n⟩ := h z hz
    · exact ⟨nofun, fun q => absurd hk q⟩
    · exact ⟨fun _ _ q => by cases q; exact ⟨e ▸ List.getElem?_eq_getElem l, n⟩, fun q => absurd hk q⟩
theorem Timed.reply {F : Face (setup Γ C)} {μ : Mode F} {e k x g z} (h : Timed a) (hw : a.wait = some (e, k)) (hb : Took a b x) (hz : Next (k g).run z) : Timed (runAfter μ b z) :=
  Timed.after hb.kept (by rw [hb.dg]; exact (h.wait e k hw).2 g) (by rw [hb.dg]; exact (List.getElem?_eq_some_iff.1 (h.wait e k hw).1).1) hz
theorem timed_start {F : Face (setup Γ C)} {μ : Mode F} {t : Moulin.Engine.Task (setup Γ C)} {j x z} (ht : t.to = none) (hz : Next ((Moulin.Engine.scene (rules r) s t).party j x).run z) :
    Timed (runAfter μ (.fresh j t x) z) ∧ (runAfter μ (.fresh j t x) z).wait ≠ none := by
  have p := script_party (Moulin.Engine.scene (rules r) s t) ht (deep_layout t) j x
  refine ⟨Timed.after rfl p (Nat.zero_le _) hz, ?_⟩
  unfold Moulin.Engine.Scene.party Moulin.Engine.Scene.front at hz
  rw [LawfulMonad.bind_assoc, fly_bind_run] at hz
  cases hz; nofun
theorem Timed.drop (h : Timed a) : Timed { a with wait := none } := ⟨nofun, h.kept⟩
/-- The echo of a waiting run, by its place. -/
theorem Timed.echo {e k} (h : Timed a) (hw : a.wait = some (e, k)) : past a.dg ≤ 6 ∧ e ≠ some .four ∧ e ≠ some .final ∧ (e = some .three ↔ past a.dg = 5) := by
  have q := (h.wait e k hw).1
  have lt := (List.getElem?_eq_some_iff.1 q).1
  rw [length_echoes] at lt
  unfold past
  generalize a.dg.2.length = n at q lt ⊢
  simp only [echoes, echoList] at q
  generalize (request (order a.dg.1)).R = R at q lt ⊢
  rcases n with _ | _ | _ | n
  iterate 3 cases q; exact ⟨by omega, nofun, nofun, iff_of_false nofun (by omega)⟩
  simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at q
  by_cases c : n < R + 3
  · rw [List.getElem?_append_left (by simpa using c), List.getElem?_replicate, if_pos c] at q
    cases q; exact ⟨by omega, nofun, nofun, iff_of_false nofun (by omega)⟩
  rw [List.getElem?_append_right (by simpa using c), List.length_replicate] at q
  obtain ⟨i, rfl⟩ : ∃ i, n = R + 3 + i := ⟨n - (R + 3), by omega⟩
  rw [Nat.add_sub_cancel_left] at q
  rcases i with _ | _ | _ | _ | i <;> cases q
  exacts [⟨by omega, nofun, nofun, iff_of_false nofun (by omega)⟩, ⟨by omega, nofun, nofun, iff_of_false nofun (by omega)⟩, ⟨by omega, nofun, nofun, iff_of_true rfl (by omega)⟩,
    ⟨by omega, nofun, nofun, iff_of_false nofun (by omega)⟩]

end Glaze.Game.Joined.OnEngine
