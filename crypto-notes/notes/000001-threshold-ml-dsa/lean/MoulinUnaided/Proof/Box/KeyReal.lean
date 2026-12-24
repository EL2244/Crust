import MoulinUnaided.Proof.Box.KeyRealMix
open Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
namespace KeyReal
variable {G : Setup} {O : Table} {t : Fam G} {s : State G} {h : Party G} {u : Run G}

def atLead (h : Party G) (x : Fin 4 → Row (Fin 3) Moulin.Fp) (j : Party G) (m : Conversion Moulin.Fp) : Conversion Moulin.Fp := if j = h then ⟨m.tie, x⟩ else m
def Fam.start (t : Fam G) (s : State G) (u : Run G) (st : Party G → Stage G) (h : Party G) (x : Omega → Fin 4 → Row (Fin 3) Moulin.Fp)
    (b : Vec 5 Moulin.Fp) (mb : Fin 21 → Moulin.Fp) : Fam G :=
  ⟨began s u st, update t.f t.s.runs.length fun j ω => atLead h (x ω) j,
    update t.gh t.s.runs.length fun ω => some (b, mb, ω), t.fooled, insert t.s.runs.length t.S⟩
structure Opens (t : Fam G) (s : State G) (u : Run G) (h : Party G) : Prop where
  runs : s.runs = t.s.runs
  member : s.place = t.s.place
  lead : lead u.parties = some h
  counted : s.runs.length + 1 = s.made + s.batches + s.reshares ∧ s.made ≤ G.R ∧ s.batches ≤ G.B ∧ s.reshares ≤ G.Rh
  paid : G.R - s.made + (G.Rh - s.reshares) < G.R - t.s.made + (G.Rh - t.s.reshares)
theorem start_inv (i : t.Inv) (o : Opens t s u h) (st x b mb) : (t.start s u st h x b mb).Inv where
  counted := ⟨(List.length_append (bs := [u])).trans o.counted.1, o.counted.2⟩
  waits r j l w := by
    by_cases e : r = t.s.runs.length
    · subst e; exact ⟨mem_insert_self .., b, mb, fun ω => by simp only [Fam.start, update_self]⟩
    · have y := began_old (o.runs ▸ e) l
      have z := i.waits r j (by simpa only [State.Leads, o.runs] using y.1)
        (o.member ▸ (congrArg (·.stage.Waits) y.2).mp w)
      exact ⟨mem_insert_of_mem z.1, by simpa only [Fam.start, update_of_ne e] using z.2⟩
  other r j n := by
    by_cases e : r = t.s.runs.length
    · subst e
      have ne : j ≠ h := fun y => n ⟨u, by simp [Fam.start, began, State.start, o.runs], y ▸ o.lead⟩
      simp only [Fam.start, update_self]
      exact funext₂ fun _ _ => if_neg ne
    · simp only [Fam.start, update_of_ne e]
      exact i.other r j fun l => n (start_leads (congrArg (· ++ [u]) o.runs) l)
theorem start_pot (o : Opens t s u h) (st x b mb) : (t.start s u st h x b mb).pot ≤ t.pot := by
  refine add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 ?_) _)
  have := card_insert_le t.s.runs.length t.S
  have := o.paid
  show #(insert t.s.runs.length t.S) + (G.R - s.made) + (G.Rh - s.reshares) ≤ _
  omega
theorem Opens.lt (o : Opens t s u h) : t.s.runs.length < G.runs := by
  have := o.counted; rw [o.runs] at this
  unfold Setup.runs; omega
theorem start_at (o : Opens t s u h) {st st' x} (b mb n ω) (e : ∀ j, st' j = (st j).recast (atLead h (x ω) j)) :
    (t.start s u st h x b mb).at (setAt n t.s.runs.length ω) = (began (s.recast (t.casts n)) u st',
      ⟨update (t.at n).2.ghost t.s.runs.length (some (b, mb, ω)), t.fooled⟩) := by
  refine Prod.ext (began_recast (fun r hr => funext fun j => ?_) fun j => ?_).symm
    (congrArg (Log.mk · _) (funext fun r => ?_))
  · rw [o.runs] at hr
    simp only [Fam.casts, Fam.start, update_of_ne hr, nth_setAt_ne _ _ hr]
  · simp only [Fam.casts, Fam.start, o.runs, update_self, nth_setAt _ _ o.lt, e]
  · by_cases hr : r = t.s.runs.length
    · subst hr; simp only [Fam.start, update_self, nth_setAt _ _ o.lt]
    · simp only [Fam.start, update_of_ne hr, nth_setAt_ne _ _ hr, Fam.at]
theorem truth_plus (z : Conversion Moulin.Fp) (b mb ω α α') : (z.plus b mb (byRows ω) α α').truth z =
    (b, fun l => mb (Fin.divNat (m := 7) (n := 3) l) (Fin.modNat (m := 7) l), ω) := by
  have e (x y v : Moulin.Fp) : x + (v - y) - x + y = v := by ring
  exact Prod.ext (funext fun _ => e ..) (Prod.ext (funext fun _ => e ..)
    (funext fun l => (e ..).trans (congrFun (byRows.left_inv ω) l)))
theorem newest_began {st : Party G → Stage G} (l : lead u.parties = some h) {m : Conversion Moulin.Fp}
    (e : (∃ y, st h = .made m y) ∨ ∃ y, st h = .resharing y m) : (began s u st).newest h = some m := by
  have x : ((began s u st).place ((began s u st).runs.length - 1) h).stage = st h := by
    simp only [began, State.start, List.length_append, List.length_singleton, Nat.add_sub_cancel, update_self,
      if_neg (mem_sdiff.1 (lead_mem l)).2]
  rw [State.newest, x]
  rcases e with ⟨y, e⟩ | ⟨y, e⟩ <;> rw [e]
theorem gate_le {x : Call G} {F : x.Reply × State G × Log → ℝ≥0∞} (i : t.Inv) (ih : After F) (o : Opens t s u h) {z : Conversion Moulin.Fp}
    (named : t.s.named x = some (h, z)) (quiet : ∀ s' gh, ¬ State.Fooling O s' gh x) (a : x.Reply)
    (a' : Draws G → Omega → x.Reply) (ha : ∀ n ω, a' n ω = a) (b mb α α')
    (st : Omega → Party G → Stage G) (lead : ∀ ω, (∃ y, st ω h = .made (z.plus b mb (byRows ω) α α') y) ∨
      ∃ y, st ω h = .resharing y (z.plus b mb (byRows ω) α α'))
    (e : ∀ ω j, st ω j = (st 0 j).recast (atLead h (z.plus b mb (byRows ω) α α').ω j)) :
    avg (unif (Draws G)) (fun n => avg (unif Omega) fun ω => let s' := began (s.recast (t.casts n)) u (st ω)
      F (a' n ω, s', (t.at n).2.after O (t.at n).1 x s')) ≤ t.pot := by
  simp only [ha]
  refine le_of_eq_of_le ?_ ((ih a _ (start_inv i o (st 0) (fun ω => (z.plus b mb (byRows ω) α α').ω) b
    fun l => mb (Fin.divNat (m := 7) (n := 3) l) (Fin.modNat (m := 7) l))).trans (start_pot o ..))
  refine Eq.trans ?_ ((lensAt o.lt).redraw _).symm
  refine congrArg _ (funext fun n => congrArg _ (funext fun ω => congrArg (fun y => F (a, y)) ?_))
  refine Eq.trans ?_ (start_at o _ _ n ω (e ω)).symm
  refine Prod.ext rfl ?_
  have nm : (t.at n).1.named x = some (h, z) := (named_recast ..).trans named
  simp only [Log.after, State.ghost, nm, Option.isSome_some, if_true, Option.bind_some, newest_began o.lead (lead ω),
    Option.map_some, truth_plus, quiet, or_false]
  rfl

theorem sent_congr {x y : Conversion Moulin.Fp} (e : x.tie = y.tie) (p w) : x.sent p w = y.sent p w := by
  simp only [Conversion.sent, e]

variable {N : Named G} {P : Finset (Party G)} {key : StoredShare}
abbrev FreeM := Signs × Moulin.Proof.Quotient × (Fin 3 → Moulin.Fp) × (Fin 127 → Auth Moulin.Fp) × Moving × Moulin.F × (Fin 256 × Fin 2 → Moulin.F)
def drawnM (N : Named G) (h : Party G) (o : KeygenOut G (Sh G)) (x : FreeM) : (Party G → Auth Moulin.Fp) × (Party G → Conversion Moulin.Fp × Image Moulin.Fp) :=
  let P := G.on N.ρ; let r := (G.cls N.ρ).row; let s := keyOf x.1; let u := o.deal.holds P N.off; let y := x.2.2.2.2
  (fun j => (fun p => u (some j) (.inl p) + o.Δ p) +
      curve Moulin.Fp N.ρ (whole r s x.2.2.1 - fun p => u none (.inl p) + o.Δ p) x.2.2.2.1 j,
    fun j => if j = h then ((o.move.map (stand P h)).plus (modP s).1 y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2,
      (o.tee.map (stand P h)).plus r s x.2.1 y.2.1 y.2.2) else (o.move.map (share P j), o.tee.map (share P j)))
def madeBy (s : State G) (N : Named G) (o : KeygenOut G (Sh G)) (a : (Party G → Auth Moulin.Fp) × (Party G → Conversion Moulin.Fp × Image Moulin.Fp)) (x : WideInputs G) :
    Firsts G × State G := let P := G.on N.ρ
  s.addKeygen N.ρ N.rid (s.Fair N (o.deal.holds P N.off)) (fun j => (a.1 j, N.heldQ P x j)) a.2
    fun j => (a.2 j).1.sent (Least P j) (x.wide j)
theorem can_make {o} (hc : s.canKeygen N = some (h, o)) : lead (G.on N.ρ) = some h ∧ N.x.out (keygen G N.ρ N.g) = some o ∧
    s.made < G.R ∧ N.Fits (G.on N.ρ) (keygen G N.ρ N.g) (·.deal) N.x := by
  simp only [State.canKeygen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq] at hc
  obtain ⟨_, h1, _, h2, ⟨h3, h4, -⟩, rfl, rfl⟩ := hc
  exact ⟨h1, h2, h3, h4⟩
theorem make_mean (law : KeygenGives) (ok : G.Ok) {o} (hc : s.canKeygen N = some (h, o)) (H : Firsts G × State G → ℝ≥0∞) :
    avg (fixed O (answer (.keygen N) s)) H =
      avg (unif FreeM) fun y => avg (N.loose.redraw h N.ρ) fun x => H (madeBy s N o (drawnM N h o y) x) := by
  obtain ⟨h1, h2, -, h4⟩ := can_make hc
  have := congrArg (avg · fun a => avg (N.loose.redraw h N.ρ) fun x => H (madeBy s N o a x))
    (law G N h o ok (lead_mem h1) h2 h4)
  rw [mean_map, mean_map] at this
  rw [answer, hc]
  simp only [fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_pure]
  exact this
theorem make_step {F} (law : KeygenGives) (ok : G.Ok) (i : t.Inv) (ih : After F) :
    avg (unif (Draws G)) (fun n => avg (logged O (.keygen N) (t.at n)) F) ≤ t.pot := by
  have can (n) : (t.s.recast (t.casts n)).canKeygen N = t.s.canKeygen N := rfl
  cases hc : t.s.canKeygen N with
  | none =>
    refine plain_step i ih (by rw [State.named, hc]; rfl) (fun n => ?_) ?_ fun _ => id
    · rw [answer, answer, can, hc]; exact (twins_pure (O := O) wrote_refl).1
    · rw [answer, hc]; exact sure_pure (calm_refl _)
  | some y =>
    obtain ⟨h, o⟩ := y
    obtain ⟨h1, -, h3, -⟩ := can_make hc
    have c := i.counted
    simp only [logged, mean_map, fun n => make_mean (O := O) (s := (t.at n).1) law ok hc]
    refine redraw_le (Lens.snd.comp (Lens.snd.comp (Lens.snd.comp (Lens.snd.comp (Lens.fst.comp (Lens.snd.comp Lens.fst))))))
      fun ⟨sg, qm, tk, ψ, ⟨mb, ω₀, α, α'⟩, β, β'⟩ => swap_le fun x => ?_
    let own (v) := drawnM N h o (sg, qm, tk, ψ, (mb, v, α, α'), β, β')
    refine gate_le (s := { t.s.keep (t.s.Fair N (o.deal.holds (G.on N.ρ) N.off)) fun j =>
        ((own 0).1 j, N.heldQ (G.on N.ρ) x j) with made := t.s.made + 1 }) (u := .keygen t.s.made N.ρ N.rid) i ih
      ⟨rfl, rfl, h1, ⟨by have := c.1; show t.s.runs.length + 1 = t.s.made + 1 + t.s.batches + t.s.reshares; omega, h3, c.2.2⟩,
        by show G.R - (t.s.made + 1) + (G.Rh - t.s.reshares) < _; omega⟩
      (by rw [State.named, hc]; rfl) (fun _ _ => id) (madeBy t.s N o (own 0) x).1
      (fun n ω => (madeBy (t.at n).1 N o (own (byRows ω)) x).1) (fun n ω => ?_) (modP (keyOf sg)).1 mb α α'
      (fun ω j => if j ∈ G.on N.ρ then .made ((own (byRows ω)).2 j).1 ((own (byRows ω)).2 j).2 else .idle)
      (fun ω => .inl ?_) fun ω j => ?_
    · refine congrArg some (funext fun j => if_congr Iff.rfl (congrArg (fun m => some (First.mk _ _ m)) (sent_congr ?_ _ _)) rfl)
      simp only [own, drawnM]; split_ifs <;> rfl
    · simp only [own, drawnM, if_pos (mem_sdiff.1 (lead_mem h1)).1, if_true]; exact ⟨_, rfl⟩
    · simp only [own, drawnM]
      split_ifs <;> simp only [Stage.recast, atLead, *, if_true, if_false]
      rfl

abbrev FreeH := Auth Moulin.Fp × (Fin 982 → Moulin.F) × (Fin 127 → Auth Moulin.Fp) × Moving
def drawnH (P : Finset (Party G)) (N : Named G) (h : Party G) (o : ReshareOut G (Sh G)) (x : FreeH) :
    (Party G → Auth Moulin.Fp) × (Party G → Loading Moulin.Fp × Conversion Moulin.Fp) := let u := o.deal.holds P N.off; let y := x.2.2.2
  (fun j => (fun p => u (some j) (.inl p)) + curve Moulin.Fp N.ρ (x.1 - fun p => u none (.inl p)) x.2.2.1 j,
    fun j => if j = h then ((o.entry.map (stand P h)).plus x.1 x.2.1,
      (o.move.map (stand P h)).plus x.1.v.s.1 y.1 y.2.1 y.2.2.1 y.2.2.2) else (o.entry.map (share P j), o.move.map (share P j)))
def handedBy (s : State G) (P : Finset (Party G)) (key : StoredShare) (N : Named G) (o : ReshareOut G (Sh G))
    (a : (Party G → Auth Moulin.Fp) × (Party G → Loading Moulin.Fp × Conversion Moulin.Fp)) (x : WideInputs G) (π : Streams G (Auth Moulin.Fp)) : Firsts G × State G :=
  s.addReshare P key N.ρ N.rid (s.Fair N (o.deal.holds P N.off)) π (fun j => (a.1 j, N.heldQ P x j)) a.2
    fun j => (a.2 j).2.sent (Least P j) (x.wide j)
theorem can_hand {o} (hc : s.canReshare P key N = some (h, o)) : lead P = some h ∧ N.x.out (reshare G N.ρ N.g) = some o ∧
    s.reshares < G.Rh ∧ N.Fits P (reshare G N.ρ N.g) (·.deal) N.x := by
  simp only [State.canReshare, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq] at hc
  obtain ⟨_, h1, _, h2, ⟨h3, -, -, -, h6, -⟩, rfl, rfl⟩ := hc
  exact ⟨h1, h2, h3, h6⟩
theorem hand_mean (law : ReshareGives) (ok : G.Ok) {o} (hc : s.canReshare P key N = some (h, o)) (H : Firsts G × State G → ℝ≥0∞) :
    avg (fixed O (answer (.reshare P key N) s)) H = avg (unif FreeH) fun y => avg (N.loose.redraw h N.ρ) fun x =>
      avg (unif (Streams G (Auth Moulin.Fp))) fun π => H (handedBy s P key N o (drawnH P N h o y) x π) := by
  obtain ⟨h1, h2, -, h4⟩ := can_hand hc
  have := congrArg (avg · fun a => avg (N.loose.redraw h N.ρ) fun x => avg (unif (Streams G (Auth Moulin.Fp))) fun π =>
    H (handedBy s P key N o a x π)) (law G N P h o ok (mem_sdiff.1 (lead_mem h1)).1 h2 h4)
  rw [mean_map, mean_map] at this
  rw [answer, hc]
  simp only [fixed_bind, fixed_sample, fixed_pure, mean_bind, mean_pure]
  exact this
theorem hand_step {F} (law : ReshareGives) (ok : G.Ok) (i : t.Inv) (ih : After F) :
    avg (unif (Draws G)) (fun n => avg (logged O (.reshare P key N) (t.at n)) F) ≤ t.pot := by
  have can (n) : (t.s.recast (t.casts n)).canReshare P key N = t.s.canReshare P key N := rfl
  cases hc : t.s.canReshare P key N with
  | none =>
    refine plain_step i ih (by rw [State.named, hc]; rfl) (fun n => ?_) ?_ fun _ => id
    · rw [answer, answer, can, hc]; exact (twins_pure (O := O) wrote_refl).1
    · rw [answer, hc]; exact sure_pure (calm_refl _)
  | some y =>
    obtain ⟨h, o⟩ := y
    obtain ⟨h1, -, h3, -⟩ := can_hand hc
    have c := i.counted
    simp only [logged, mean_map, fun n => hand_mean (O := O) (s := (t.at n).1) law ok hc]
    refine redraw_le (Lens.snd.comp (Lens.snd.comp (Lens.snd.comp (Lens.snd.comp Lens.fst))))
      fun ⟨k, β, ψ, mb, ω₀, α, α'⟩ => swap_le fun x => swap_le fun π => ?_
    let own (v) := drawnH P N h o (k, β, ψ, mb, v, α, α')
    refine gate_le (s := { t.s.keep (t.s.Fair N (o.deal.holds P N.off)) fun j =>
        ((own 0).1 j, N.heldQ P x j) with reshares := t.s.reshares + 1 }) (u := .reshare P key N.ρ N.rid) i ih
      ⟨rfl, rfl, h1, ⟨by have := c.1; show t.s.runs.length + 1 = t.s.made + t.s.batches + (t.s.reshares + 1); omega,
        c.2.1, c.2.2.1, h3⟩, by show G.R - t.s.made + (G.Rh - (t.s.reshares + 1)) < _; omega⟩
      (by rw [State.named, hc]; rfl) (fun _ _ => id) (handedBy t.s P key N o (own 0) x π).1
      (fun n ω => (handedBy (t.at n).1 P key N o (own (byRows ω)) x π).1) (fun n ω => ?_) k.v.s.1 mb α α'
      (fun ω j => if j ∈ P then .resharing ((own (byRows ω)).2 j).1.key ((own (byRows ω)).2 j).2
        else if j ∈ G.on N.ρ then .waiting else .idle) (fun ω => .inr ?_) fun ω j => ?_
    · refine congrArg some (funext fun j => if_congr Iff.rfl (congrArg₂ (fun (e : Loading Moulin.Fp) m =>
        some (First.mk (t.s.entry P key π j e.k) _ m)) ?_ (sent_congr ?_ _ _)) rfl)
      all_goals simp only [own, drawnH]; split_ifs <;> rfl
    · simp only [own, drawnH, if_pos (mem_sdiff.1 (lead_mem h1)).1, if_true]; exact ⟨_, rfl⟩
    · simp only [own, drawnH]
      split_ifs <;> simp only [Stage.recast, atLead, *, if_true, if_false]
      rfl
end KeyReal
end MoulinUnaided.Box
