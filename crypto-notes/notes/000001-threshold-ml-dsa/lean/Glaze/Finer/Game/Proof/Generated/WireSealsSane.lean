import Glaze.Finer.Game.Proof.Generated.WireSealsSaneRuns
-- A copy of `Glaze.Game.Proof.Generated.WireSealsSane` for cells of 11 bits and more signers.
/-! # Each move keeps the invariant of the desk -/
noncomputable section
namespace Glaze.Game.Generated.Seal
namespace Keeping
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} (C : Finset (Party Γ.ρ)) {test : Pair → Prop} (n : Numbers) (Qr k : ℕ) (z : Stock π R₀)
  (i : Party Γ.ρ) (run : ℕ)

theorem lv_each {Q α : Type} {V : Q → Type} {m : ℕ} {f : Fin m → Prog Q V α} {P : Fin m → α → Prop} (h : ∀ j, Leaves (P j) (f j)) :
    Leaves (fun v => ∀ j, P j (v j)) (each m f) := by
  induction m with
  | zero => exact fun j => j.elim0
  | succ m ih => exact lv_bind (h 0) fun a ha => lv_bind (ih fun j => h j.succ) fun v hv => Fin.cases ha hv
/-- Calls of the register by corrupt parties keep honest keys and live keys. -/
theorem calm_register {Q : Type} {V : Q → Type} {c : Option (Party Γ.ρ)} (h : ∀ j ∈ c, j ∈ C) (x : Ask₆ π) (g : Register π) :
    Leaves (fun r => (∀ l ∉ C, r.2.keys l = g.keys l) ∧ r.2.live = g.live) (register (Q := Q) (R := V) (· ∈ C) c x g) := by
  cases x with
  | enrol vk ek =>
    refine lv_pure ?_
    dsimp only; split_ifs
    · exact ⟨fun _ _ => rfl, rfl⟩
    · cases c with
      | none => exact ⟨fun _ _ => rfl, rfl⟩
      | some j => exact ⟨fun l hl => update_of_ne (fun e : l = j => hl (e ▸ h j rfl)) .., rfl⟩
  | describe => exact ⟨fun _ _ => rfl, rfl⟩
  | live x => refine lv_pure ?_; dsimp only; rw [if_neg fun ⟨j, hj, b⟩ => b (h j hj)]; exact ⟨fun _ _ => rfl, rfl⟩
  | coins x y => exact lv_ite (fun _ => lv_map (lv_all _ fun _ => ⟨fun _ _ => rfl, rfl⟩)) fun _ => lv_map (lv_all _ fun _ => ⟨fun _ _ => rfl, rfl⟩)
variable {C z i run}
theorem congr {d d' : Desk π test} (h : Sane C z d) (u : Unique d') (w : d'.log = d.log) (c : d'.count = d.count) (f : d'.first = d.first) (v : d'.view = d.view)
    (g : d'.game.state = d.game.state) (s : d'.board.signed = d.board.signed) (k : ∀ l ∉ C, d'.register.keys l = d.register.keys l)
    (l : d'.register.live = d.register.live) : Sane C z d' := by
  have r (j run') : d'.runOf j run' = d.runOf j run' := by rw [Desk.runOf, g]; rfl
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, fun j hj => (k j hj).trans (h.keys j hj), ?_, ?_, fun x a j => ?_, ?_⟩ <;> simp only [w, c, f, v, g, s, l, r]
  exacts [h.view, h.idle, h.count, h.started, h.own, h.links, h.firsts, h.live x (l ▸ a) j, h.loaded]
/-- The steps of key generation of a party in the log. -/
def starts (w : Log (scheme₆ π test)) (i : Party Γ.ρ) : ℕ := (unsigned w).events.countP fun | .step l _ (.inl (.keygen ..)) _ _ => l = i | _ => false
theorem starts_add (w : Log (scheme₆ π test)) (e j) : starts w j ≤ starts (w.add e) j := by
  simp only [starts, unsigned, Log.add, List.map_cons, List.countP_cons]; exact Nat.le_add_right ..
theorem starts_keygen (w : Log (scheme₆ π test)) (c a o nt) : starts (w.add (.step i run (.inl (.keygen c a)) o nt)) i = starts w i + 1 := by
  simp [starts, unsigned, Log.add]
theorem admits_starts {w : Log (scheme₆ π test)} {c a} (h : Admits C test n Qr R₀ w i run (.inl (.keygen c a))) : starts w i < R₀ := by
  refine lt_of_eq_of_lt (List.countP_congr fun e _ => ?_) h.2.1
  rcases e with ⟨l, r, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl
theorem started_add {w : Log (scheme₆ π test)} {j r t} (h : w.Started j r t) (e) : (w.add e).Started j r t :=
  let ⟨o, nt, m⟩ := h; ⟨o, nt, List.mem_cons_of_mem _ m⟩
/-- What a step does to counts and first messages. -/
def Counted (C : Finset (Party Γ.ρ)) (z : Stock π R₀) (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₆ π) (d d' : Desk π test) : Prop :=
  d'.register.keys = d.register.keys ∧ (d'.count = d.count ∧ d'.first = d.first ∨ ∃ c a b s, x = .inl (.keygen c a) ∧
    d'.count = update d.count i (d.count i + 1) ∧ d'.first = update d.first (i, run) (some (b, s)) ∧
    ∀ l ∉ C, l ≠ i → ∃ j : Fin R₀, b.tag.1 l = π.toBytes (z.link (j, i, l)).1)
theorem working_whole {d : Desk π test} {x} (h : Sane C z d) (adm : Admits C test n Qr R₀ d.log i run x) :
    Leaves (fun r => Whole C i run r.2 ∧ Counted C z i run x d r.2) (working C n Qr 0 z i run x d) := by
  have hi := adm.1
  have m : Mid C i run { d with register.fixed := True } := (mid_of h hi run).congr rfl rfl rfl (fun _ => .rfl) (fun _ _ => rfl) rfl
  have l : Local i run { d with register.fixed := True } := local_of h hi run
  have en (a) : Mid C i run (Desk.enter C { d with register.fixed := True } a) :=
    m.congr rfl rfl rfl (enter_sub _ a) (fun _ => enter_honest _ a) rfl
  have calm {p : OnChan Γ (Reply₆ π × Desk π test)} {d' : Desk π test} (a : Leaves (fun r => Whole C i run r.2) p) (b : Leaves (fun r => Calm d' r.2) p)
      (c : Calm d d') : Leaves (fun r => Whole C i run r.2 ∧ Counted C z i run x d r.2) p :=
    lv_and a (lv_mono b fun _ e => ⟨(c.trans e).keys, .inl ⟨(c.trans e).count, (c.trans e).first⟩⟩)
  have act {y t} {d' : Desk π test} (a : Mid C i run d') (f : Fit i run d' t y) (c : Calm d d') :=
    calm (a.acting n Qr (z := z) f) (acting_calm C n Qr 0 z i run y t d') c
  have same : Whole C i run { d with register.fixed := True } ∧ Counted C z i run x d { d with register.fixed := True } := ⟨⟨m, l⟩, rfl, .inl ⟨rfl, rfl⟩⟩
  unfold working; dsimp only; split
  · rename_i c a
    have lt : d.count i < R₀ := (h.count i).trans_lt (admits_starts n Qr adm)
    have no : d.first (i, run) = none := by_contra fun e => let ⟨t, s⟩ := (h.started i run e).2; adm.2.2 rfl t s
    refine lv_ite (fun _ => lv_bind (lv_each (P := fun l (y : Bytes × Shared32) => l ∉ C → l ≠ i → ∃ j : Fin R₀, y.1 = π.toBytes (z.link (j, i, l)).1) fun l => ?_)
      fun e he => lv_bind (acting_zero C n Qr z i run _ _ _) fun ⟨o, d'⟩ ⟨r, a⟩ => lv_pure ?_) fun _ => same
    · split_ifs with q q'
      · exact fun _ ne => absurd q ne
      · exact fun _ _ => ⟨_, rfl⟩
      · exact lv_all _ fun _ hl => absurd ⟨hl, lt⟩ q'
    obtain ⟨b, tg, y, new⟩ := a.did.turn
    have oy : o.1.1 = .signed (.inl ([], b)) := (congrArg Prod.fst a.reply).trans y
    simp only [oy]
    have own : ∀ y ∈ (r.2.1 run).1, y.dealt = false ∧ Owned i run { d' with
        first := update d'.first (i, run) (some (b, (e · |>.2))), seen := insert (i, b.digest) d'.seen, clash := d'.clash ∨ (i, b.digest) ∈ d'.seen } y := fun y hy => by
      rw [new] at hy; cases hy; exact ⟨rfl, b, _, update_self .., fun _ => ⟨rfl, rfl⟩, fun t => absurd rfl t⟩
    have now : d'.runOf i run = (r.2.1 run).1 := by rw [Desk.runOf, a.state, update_self]
    refine ⟨⟨(m.congr (d' := { d with register.fixed := True, count := update d.count i (d.count i + 1) }) rfl rfl rfl (fun _ => .rfl) (fun _ _ => rfl) rfl).after
      a.did a.state (fun y e => by rw [a.view, update_of_ne e]) (fun y e => ?_) a.live (by simp [y]) (fun b' e => ?_) fun y hy => ⟨(own y hy).2, by simp [(own y hy).1]⟩,
      ?_, fun y hy => own y (now ▸ hy)⟩, a.calm.keys, .inr ⟨c, _, b, _, rfl, a.calm.count, by rw [a.calm.first], fun l hl ne => tg ▸ he l hl ne⟩⟩
    · have : y ≠ (i, run) := e.elim (fun e q => e (q ▸ no)) id
      exact (update_of_ne this ..).trans (congrFun a.calm.first y)
    · rw [y] at e; cases e; exact ⟨_, update_self ..⟩
    · show d'.view (i, run) = (d'.runOf i run).map _
      rw [a.view, update_self, now, new, y]; rfl
  · rename_i t ne
    refine act m ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
    cases t <;> first | exact l | exact absurd rfl (ne _ _)
  · exact act m l ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · cases (d.view (i, run)).bind (·.2) with
    | none => exact act m trivial ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
    | some a => exact lv_ite (fun _ => act (en _) trivial ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩) fun _ => act m trivial ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  · rcases e : d.view (i, run) with _ | ⟨t, id'⟩
    · exact same
    · have tr : ∀ r ∈ d.runOf i run, r.trail = t := fun r hr => by
        have := h.view i hi run; rw [e, hr] at this; cases this; rfl
      refine lv_ite (fun _ => ?_) fun _ => act m trivial ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
      split_ifs with a b
      · exact calm ((en _).dealing n Qr fun r hr => (tr r hr).trans (List.length_eq_zero_iff.1 a)) (dealing_calm C n Qr 0 z i run _ _)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
      · exact calm ((en _).reading n Qr fun r hr => tr r hr ▸ b) (reading_calm C n Qr 0 z i run _ _ _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
      · exact act (en _) (fun r hr => ⟨fun q => a (by rw [← tr r hr, q]; rfl), fun _ => by rw [tr r hr]⟩) ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩
theorem step_sane {d d' : Desk π test} {x o nt} (h : Sane C z d) (hi : i ∉ C) (w : Whole C i run d') (c : Counted C z i run x d d') (u : Unique d') :
    Sane C z { d' with log := d.log.add (.step i run x o nt) } := by
  have l (j) (hj : j ∉ C) (run') : Local j run' d' := by
    by_cases e : (j, run') = (i, run)
    · cases e; exact w.2
    · exact w.1.rest j hj run' e
  refine ⟨u, fun j hj r => (l j hj r).1, fun j hj r y hy => ((l j hj r).2 y hy).1, fun j => ?_, fun j r e => ?_, fun j hj r y hy => ((l j hj r).2 y hy).2,
    fun j hj => (congrFun c.1 j).trans (h.keys j hj), fun j r y e => ?_, w.1.firsts, w.1.live, w.1.loaded⟩ <;>
    obtain ⟨a, f⟩ | ⟨_, _, b, s, rfl, a, f, k⟩ := c.2
  · exact (congrFun a j).trans_le ((h.count j).trans (starts_add ..))
  · refine (congrFun a j).trans_le ?_
    by_cases e : j = i
    · subst e; rw [update_self]; exact (Nat.succ_le_succ (h.count j)).trans_eq (starts_keygen ..).symm
    · rw [update_of_ne e]; exact (h.count j).trans (starts_add ..)
  · exact (h.started j r (f ▸ e)).imp_right fun ⟨t, a⟩ => ⟨t, started_add a _⟩
  · by_cases q : (j, r) = (i, run)
    · cases q; exact ⟨hi, _, _, _, List.mem_cons_self⟩
    · exact (h.started j r fun n => e ((congrFun f _).trans ((update_of_ne q ..).trans n))).imp_right fun ⟨t, a⟩ => ⟨t, started_add a _⟩
  · exact h.links j r y (f ▸ e)
  · replace e := (congrFun f _).symm.trans e
    by_cases q : (j, r) = (i, run)
    · cases q; rw [update_self] at e; cases e; exact k
    · rw [update_of_ne q] at e; exact h.links j r y e
theorem desk_sane {d : Desk π test} (h : Sane C z d) (x) : Leaves (fun r => Sane C z r.2) (desk C n Qr 0 z x d) := by
  suffices g : Leaves (fun r => Unique r.2 → Sane C z r.2) (desk C n Qr 0 z x d) from
    lv_mono (lv_and g (desk_noted C n Qr 0 z x d)) fun _ a => a.1 (a.2.unique h.unique)
  rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact lv_map (lv_all _ fun _ _ => h)
  · cases y <;> simp only [desk]
    · exact lv_map (lv_all _ fun _ _ => h)
    · exact lv_map (lv_all _ fun _ _ => h)
    · generalize (if _ ∈ C then _ else _ : Party Γ.ρ × Party Γ.ρ) = p
      split <;> refine lv_seq _ fun _ => ?_ <;> rw [if_neg (by simp)] <;>
        exact lv_map (lv_all _ fun _ u => congr h u rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) rfl)
  · exact lv_ite (fun a => lv_map (lv_mono (working_whole n Qr h a) fun _ b u => step_sane h a.1 b.1 b.2 u)) fun _ _ => h
  · exact fun _ => h
  · simp only [desk]
    refine lv_ite (fun hc => ?_) fun _ _ => h
    have own (x : Ask₆ π) : Leaves (fun r => Unique r.2 → Sane C z r.2) ((fun r => (some r.1, { d with register := r.2 })) <$>
        register (Q := Chan Γ) (R := Chan.Ans) (· ∈ C) c x d.register) :=
      lv_map (lv_mono (calm_register C hc x _) fun _ a u => congr h u rfl rfl rfl rfl rfl rfl a.1 a.2)
    rcases x with ⟨a, y⟩ | _ | a | ⟨a, y⟩
    · exact own (.enrol a y)
    · exact own .describe
    · exact own (.live a)
    refine lv_ite (fun _ => lv_map (lv_mono (lv_and (ideal_signed C c (.coins a y) nofun d) (ideal_inside C c (.coins a y) d)) ?_)) fun _ => own (.coins a y)
    rintro ⟨_, _⟩ ⟨s, b, o, rfl, -⟩ u
    exact congr h u rfl rfl rfl rfl rfl s (fun _ _ => rfl) rfl
theorem start_sane : Sane C z (start C z : Desk π test) :=
  ⟨⟨nofun, fun _ => nofun⟩, fun _ _ _ => rfl, fun _ _ _ => nofun, fun _ => Nat.zero_le _, fun _ _ e => absurd rfl e, fun _ _ _ => nofun, fun _ _ => rfl, nofun,
    fun _ _ _ => nofun, nofun, fun _ _ _ e => absurd rfl e⟩

end Keeping
theorem keeps : Keeps := fun _ _ _ _ _ n Qr _ => ⟨Keeping.start_sane, fun x _ h => Keeping.desk_sane n Qr h x⟩

end Glaze.Game.Generated.Seal
